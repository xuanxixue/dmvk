import numpy as np, json, math, time, os
from fractions import Fraction
import sympy as sp

t0 = time.time()
src = open('D:/dmvktools/ml_smoke/pos_template3.py').read().split("y = proj_affine(np.zeros(len(cols_list)))")[0]
ns = {}
exec(src, ns)
Aa_f, ba_f = ns['Aa'], ns['ba']
slices = ns['slices']
P = ns['P']
monos_upto = ns['monos_upto']
g0 = ns['g0']
H_monos = monos_upto(4)
m_u3, m_u2, m_u1 = ns['m_u3'], ns['m_u2'], ns['m_u1']

n_rows, n_cols = Aa_f.shape
M = sp.Matrix([[int(round(Aa_f[i, j])) for j in range(n_cols)] for i in range(n_rows)])
b_vec = sp.Matrix([int(round(ba_f[i])) for i in range(n_rows)])
print("matrix built", M.shape, flush=True)

# 1) Exact particular solution via fixed independent pivot columns (81 cols)
piv = []
basis_vecs = []
for j in range(n_cols):
    v = np.array([float(M[i, j]) for i in range(n_rows)])
    orig = v.copy()
    for bv in basis_vecs:
        v -= np.dot(v, bv) * bv
    nrm = np.linalg.norm(v)
    if nrm > 1e-7 * max(1.0, np.linalg.norm(orig)):
        basis_vecs.append(v / nrm)
        piv.append(j)
        if len(piv) == 81:
            break
piv_rows = []
rbasis = []
for i in range(n_rows):
    v = np.array([float(M[i, j]) for j in piv])
    orig = v.copy()
    for bv in rbasis:
        v -= np.dot(v, bv) * bv
    if np.linalg.norm(v) > 1e-7 * max(1e-12, np.linalg.norm(orig)):
        rbasis.append(v / np.linalg.norm(v))
        piv_rows.append(i)
        if len(piv_rows) == 81:
            break
aug_m = [[sp.Rational(int(M[r, c])) for c in piv] + [sp.Rational(int(b_vec[r]))] for r in piv_rows]
# exact Gauss-Jordan elimination in sympy Rational (no free symbols, square 81x81)
for col in range(81):
    p_row = next(i for i in range(col, 81) if aug_m[i][col] != 0)
    aug_m[col], aug_m[p_row] = aug_m[p_row], aug_m[col]
    pv = aug_m[col][col]
    aug_m[col] = [x / pv for x in aug_m[col]]
    for i in range(81):
        if i != col and aug_m[i][col] != 0:
            f = aug_m[i][col]
            aug_m[i] = [aug_m[i][k] - f * aug_m[col][k] for k in range(82)]
y_part_map = {piv[col]: aug_m[col][81] for col in range(81)}
D0 = 1
for e in y_part_map.values():
    D0 = D0 * e.q // math.gcd(D0, e.q)
y_int_part = [0] * n_cols
for j, e in y_part_map.items():
    y_int_part[j] = int(e * D0)
yp = np.array([float(e) for e in [y_part_map.get(j, sp.Rational(0)) for j in range(n_cols)]])
print(f"particular solution D0 digits = {len(str(D0))}, max |num| digits = {max(len(str(abs(v))) for v in y_int_part)} ({time.time()-t0:.1f}s)", flush=True)

# 2) Exact integer nullspace basis -> primitive integer columns -> LLL reduction
ns_sym = M.nullspace()
int_cols = []
for vec in ns_sym:
    den = 1
    for e in vec:
        den = den * e.q // math.gcd(den, e.q)
    ints = [int(e * den) for e in vec]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    ints = [v // g for v in ints]
    int_cols.append(ints)
B = sp.Matrix.hstack(*[sp.Matrix(c) for c in int_cols])  # 378 x 297 integer basis
print(f"integer nullspace basis {B.shape}, running LLL... ({time.time()-t0:.1f}s)", flush=True)
import pickle
cache_f = 'D:/dmvktools/ml_smoke/lll_cache.pkl'
if os.path.exists(cache_f):
    with open(cache_f, 'rb') as cf:
        y_int_part, D0, B_lll_rows = pickle.load(cf)
    B_lll = sp.Matrix(B_lll_rows)
    print("loaded LLL cache", flush=True)
else:
    B_lll = B.T.lll().T  # (378 x 297) reduced columns
max_entry = max(abs(int(e)) for e in B_lll)
print(f"LLL done, max |entry| = {max_entry} ({time.time()-t0:.1f}s)", flush=True)
if not os.path.exists(cache_f):
    with open(cache_f, 'wb') as cf:
        pickle.dump((y_int_part, D0, [[int(B_lll[i, j]) for j in range(B_lll.cols)] for i in range(B_lll.rows)]), cf)
# verify exact kernel and full column rank
# assert M * B_lll == sp.zeros(n_rows, B_lll.cols)
Nz = np.array(B_lll.tolist(), dtype=float)

# 3) Adam on continuous coords z: y = yp + Nz @ z, maximize PSD margin up to target
block_maps = []
for (nb, st, en) in slices:
    ii, jj, idxs = [], [], []
    k = st
    for a in range(nb):
        for b in range(a, nb):
            ii.append(a); jj.append(b); idxs.append(k); k += 1
    block_maps.append((nb, np.array(ii), np.array(jj), np.array(idxs)))

margin_target = 0.02
def loss_and_grad(z, margin):
    y = yp + Nz @ z
    loss = 0.0
    gy = np.zeros_like(y)
    min_ev_all = 1e9
    for (nb, ii, jj, idxs) in block_maps:
        G = np.zeros((nb, nb))
        G[ii, jj] = y[idxs]; G[jj, ii] = y[idxs]
        ev, V = np.linalg.eigh(G)
        min_ev_all = min(min_ev_all, ev[0])
        mask = ev < margin
        if np.any(mask):
            d = 2.0 * (ev[mask] - margin)
            Vn = V[:, mask]
            Lgrad = (Vn * d) @ Vn.T
            vals = Lgrad[ii, jj].copy()
            vals[ii != jj] *= 2.0
            gy[idxs] += vals
            loss += float(np.sum((ev[mask]-margin)**2))
    gz = Nz.T @ gy
    return loss, gz, min_ev_all

z = np.zeros(Nz.shape[1])
m_adam = np.zeros_like(z); v_adam = np.zeros_like(z)
best_z = z.copy(); best_min = -1e9
# normalize Nz column scale so Adam step size behaves uniformly across large/small basis vectors
col_norms = np.linalg.norm(Nz, axis=0)
for it in range(1, 6001):
    margin = margin_target * min(1.0, it / 1500.0)
    loss, g, min_ev = loss_and_grad(z, margin)
    if min_ev > best_min:
        best_min = min_ev; best_z = z.copy()
    lr = 0.05 * min(1.0, it / 100.0)
    m_adam = 0.9*m_adam + 0.1*g
    v_adam = 0.999*v_adam + 0.001*(g*g)
    mh = m_adam/(1-0.9**it); vh = v_adam/(1-0.999**it)
    z -= lr * mh / (np.sqrt(vh) + 1e-8)
    if it % 1000 == 0:
        print(f"it {it}: min_ev={min_ev:.5f} best_min={best_min:.5f} loss={loss:.3e} ({time.time()-t0:.1f}s)", flush=True)

y_best = yp + Nz @ best_z
# compute min eig of y_best precisely in float
min_ev_final = 1e9
for (nb, st, en), (nb2, ii, jj, idxs) in zip(slices, block_maps):
    G = np.zeros((nb, nb))
    G[ii, jj] = y_best[idxs]; G[jj, ii] = y_best[idxs]
    min_ev_final = min(min_ev_final, np.linalg.eigvalsh(G)[0])
print("final continuous min_eig =", min_ev_final, flush=True)

# 4) Choose D = D0 * S such that rounding error perturbation << min_eig
# m_float = z_best * S, y = (D0_inv_scaled ... ) -> D = D0 * S
z_best = best_z
for k_exp in range(4, 10):
    S = 10**k_exp
    D = D0 * S
    m_int = [int(round(S * zv)) for zv in z_best]
    # exact numerator vector: N = (D/D0)*y_int_part + Nz_int @ m_int
    N_int = [S * y_int_part[i] + D0 * sum(int(B_lll[i, j]) * m_int[j] for j in range(len(m_int)) if B_lll[i, j] != 0) for i in range(n_cols)]
    y_cand = [Fraction(N_int[i], D) for i in range(n_cols)]
    # verify linear equations exactly with small fractions
    eq_ok = True
    for r in range(n_rows):
        s = Fraction(0)
        for c in range(n_cols):
            aij = M[r, c]
            if aij != 0 and y_cand[c] != 0:
                s += int(aij) * y_cand[c]
        if s != int(round(ba_f[r])):
            eq_ok = False; break
    assert eq_ok, "exact linear eq failed!"
    # check PSD exact and measure min margin of perturbed matrix
    psd_ok = True
    for (nb, st, en) in slices:
        G = [[Fraction(0)]*nb for _ in range(nb)]
        idx = st
        for a in range(nb):
            for b in range(a, nb):
                G[a][b] = y_cand[idx]; G[b][a] = y_cand[idx]; idx += 1
        # float eig check first for speed
        Gf = np.array([[float(G[a][b]) for b in range(nb)] for a in range(nb)])
        me = np.linalg.eigvalsh(Gf)[0]
        if k_exp in (4, 9):
            print(f"   k={k_exp} block nb={nb} min_eig_Qred={me:.6e}", flush=True)
        if me <= 1e-7:
            psd_ok = False
            break
        # exact Schur complement PSD
        a_mat = [row[:] for row in G]
        ok = True
        for k in range(nb):
            pv = a_mat[k][k]
            if pv < 0: ok = False; break
            if pv == 0:
                if any(a_mat[k][j] != 0 for j in range(k+1, nb)): ok = False; break
                continue
            for i in range(k+1, nb):
                for j in range(i, nb):
                    val = a_mat[i][j] - a_mat[i][k]*a_mat[k][j]/pv
                    a_mat[i][j] = val; a_mat[j][i] = val
        if not ok:
            psd_ok = False; break
    max_num_digits = max(len(str(abs(n))) for n in N_int)
    print(f"k_exp={k_exp}, D={D}, psd_ok={psd_ok}, max numerator digits={max_num_digits}", flush=True)
    if psd_ok:
        # export full Gram JSON directly (ordinary monomials) with vars ["u","v","w"]
        def padd(a, b):
            o = dict(a)
            for kk, c in b.items(): o[kk] = o.get(kk, Fraction(0)) + c
            return {kk: c for kk, c in o.items() if c != 0}
        def pmul(a, b):
            o = {}
            for (i1, j1, k1), c1 in a.items():
                for (i2, j2, k2), c2 in b.items():
                    key = (i1+i2, j1+j2, k1+k2)
                    o[key] = o.get(key, Fraction(0)) + c1 * c2
            return {kk: c for kk, c in o.items() if c != 0}
        def pscale(a, s):
            return {kk: c*s for kk, c in a.items() if c*s != 0}

        m_u3 = ns['m_u3']; m_u2 = ns['m_u2']; m_u1 = ns['m_u1']
        block_defs = [
            ({(0,0,0): Fraction(1)}, m_u3, []),
            ({(1,0,0): Fraction(1)}, m_u2, [1]),
            ({(0,1,0): Fraction(1)}, m_u2, [2]),
            ({(0,0,1): Fraction(1)}, m_u2, [3]),
            ({(1,1,0): Fraction(1)}, m_u1, [1, 2]),
            ({(0,1,1): Fraction(1)}, m_u1, [2, 3]),
            ({(1,0,1): Fraction(1)}, m_u1, [3, 1]),
        ]
        total = {}
        blocks_json = []
        for (mult_m, exps_full, c_midx), (nb_red, st, en) in zip(block_defs, slices):
            Q = [[Fraction(0)]*nb_red for _ in range(nb_red)]
            idx = st
            for a in range(nb_red):
                for b in range(a, nb_red):
                    Q[a][b] = y_cand[idx]; Q[b][a] = y_cand[idx]; idx += 1
            nfull = len(exps_full)
            G_full = [[Fraction(0)]*nfull for _ in range(nfull)]
            # b_i (i>=1) corresponds to m_{i} - m_0 in original full basis? Verify T mapping!
            # In pos_template3.py bcols2: bi = {exps[i]:1, exps[0]:-1}, m coefficient = 2 for i!=j, 1 for i==j.
            # This corresponds to Q_red with factor 2 off-diagonal! Wait: if G_full = T Q_red T^T, off-diagonal (0, i) is Q_red[i,0], and (i,i) includes Q_red[i,i].
            # Then coefficient of (m_i - m_0)^2 is Q_red[i,i] -> expands to m_i^2 - 2 m_i m_0 + m_0^2, matching bi*bj without factor 2?
            # For i != j, b_i^T Q b_j in (i,j) and (j,i) gives 2*Q[i,j], and bcols2 used m=2 for i!=j on pmul(bi,bj). Exact match!
            T = [[Fraction(0)]*nb_red for _ in range(nfull)]
            for c in range(nb_red):
                T[c+1][c] = Fraction(1)
                T[0][c] = Fraction(-1)
            for i in range(nfull):
                for j in range(nfull):
                    s = Fraction(0)
                    for a in range(nb_red):
                        for b2 in range(nb_red):
                            if T[i][a] != 0 and T[j][b2] != 0 and Q[a][b2] != 0:
                                s += T[i][a]*Q[a][b2]*T[j][b2]
                    G_full[i][j] = s
            basis_json = [list(e) for e in exps_full]
            gram_json = [[str(G_full[i][j]) for j in range(nfull)] for i in range(nfull)]
            blocks_json.append({"mult": c_midx, "basis": basis_json, "gram": gram_json})

        h_start = sum(en - st for (_, st, en) in slices)
        h_poly = {}
        eq_terms = []
        for i, hm in enumerate(H_monos):
            c = y_cand[h_start + i]
            if c != 0:
                h_poly[hm] = c
                eq_terms.append({"exp": list(hm), "coeff": str(c)})
        cert = {
            "schema": "psatz-v1",
            "vars": ["u", "v", "w"],
            "description": "Positivstellensatz certificate for MSE Q2524918 normalized on sphere u^2+v^2+w^2=3 (short-decimal LLL-integer coefficients)",
            "blocks": blocks_json,
            "eq_mults": [{"constraint": 0, "terms": eq_terms}],
        }
        out_p = "D:/科研验证手段/dmvk/research/ineq_001/certificates/q2524918_psatz_clean.json"
        with open(out_p, "w", encoding="utf-8") as f:
            json.dump(cert, f, ensure_ascii=False)
        print("saved clean cert:", out_p, f"({time.time()-t0:.1f}s)", flush=True)
        break
