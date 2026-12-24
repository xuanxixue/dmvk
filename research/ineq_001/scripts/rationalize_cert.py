import numpy as np, json, pickle, os
from fractions import Fraction

src = open('D:/dmvktools/ml_smoke/pos_template3.py').read().split("y = proj_affine(np.zeros(len(cols_list)))")[0]
ns = {}
exec(src, ns)
Aa_f, ba_f = ns['Aa'], ns['ba']  # (84, 378)
slices = ns['slices']
P = ns['P']
monos_upto = ns['monos_upto']
g0 = ns['g0']
H_monos = monos_upto(4)
m_u3, m_u2, m_u1 = ns['m_u3'], ns['m_u2'], ns['m_u1']

y_best = np.load('D:/dmvktools/ml_smoke/adam_base(3,2,1,H4)_y.npy')
n_rows, n_cols = Aa_f.shape

# Convert Aa, ba to exact Fractions (they are integer-valued polynomial coefficients)
A = [[Fraction(int(round(Aa_f[i, j]))) for j in range(n_cols)] for i in range(n_rows)]
b = [Fraction(int(round(ba_f[i]))) for i in range(n_rows)]
for i in range(n_rows):
    for j in range(n_cols):
        assert abs(float(A[i][j]) - Aa_f[i, j]) < 1e-9

# Choose pivot columns greedily (floating point independence check on A columns) then exact solve
piv = []
basis_vecs = []
for j in range(n_cols):
    v = np.array([float(A[i][j]) for i in range(n_rows)])
    orig = v.copy()
    for bv in basis_vecs:
        v -= np.dot(v, bv) * bv
    nrm = np.linalg.norm(v)
    if nrm > 1e-7 * max(1.0, np.linalg.norm(orig)):
        basis_vecs.append(v / nrm)
        piv.append(j)
        if len(piv) == 81:
            break
print("pivots found:", len(piv), flush=True)
free = [j for j in range(n_cols) if j not in set(piv)]
print("free count:", len(free))

# Build augmented matrix for A_piv * Y = B_all where columns of Y correspond to particular solution + each free col
# Specifically solve A_piv * X = [b | -A_free] (81 x (1+len(free)))
m = len(piv)
aug = [row[:] for row in A]  # 84 x n_cols
# Solve exact linear system A[:, piv] * X = b - sum x_f * A[:, f] via Gauss elimination with Fraction on reduced column set
# First select 81 independent rows for A_piv (81x81 invertible submatrix)
piv_rows = []
rbasis = []
for i in range(n_rows):
    v = np.array([float(A[i][j]) for j in piv])
    orig = v.copy()
    for bv in rbasis:
        v -= np.dot(v, bv) * bv
    if np.linalg.norm(v) > 1e-7 * max(1e-12, np.linalg.norm(orig)):
        rbasis.append(v / np.linalg.norm(v))
        piv_rows.append(i)
        if len(piv_rows) == m:
            break
print("independent rows:", len(piv_rows))

# Build M (m x m) exact and RHS matrix (m x (1+len(free)))
M = [[A[r][c] for c in piv] for r in piv_rows]
rhs_cols = 1 + len(free)
R = []
for r in piv_rows:
    row = [b[r]] + [-A[r][fc] for fc in free]
    R.append(row)

# Exact Gauss-Jordan on [M | R] -> [I | X]
aug_m = [M[i] + R[i] for i in range(m)]
for col in range(m):
    p_row = next(i for i in range(col, m) if aug_m[i][col] != 0)
    aug_m[col], aug_m[p_row] = aug_m[p_row], aug_m[col]
    pv = aug_m[col][col]
    aug_m[col] = [x / pv for x in aug_m[col]]
    for i in range(m):
        if i != col and aug_m[i][col] != 0:
            f = aug_m[i][col]
            aug_m[i] = [aug_m[i][k] - f * aug_m[col][k] for k in range(len(aug_m[i]))]
print("exact RREF inverse solved", flush=True)

def solve_exact(free_vals):
    # free_vals: dict mapping free_idx -> Fraction
    y = [Fraction(0) for _ in range(n_cols)]
    # particular from col 0 of X (in aug_m[i][m])
    for r_i, col_j in enumerate(piv):
        val = aug_m[r_i][m]
        for k, fc in enumerate(free):
            val += aug_m[r_i][m + 1 + k] * free_vals[fc]
        y[col_j] = val
    for fc, v in free_vals.items():
        y[fc] = v
    # verify all 84 equations exactly
    for i in range(n_rows):
        s = sum(A[i][j] * y[j] for j in range(n_cols) if A[i][j] != 0)
        if s != b[i]:
            return None
    return y

# helpers for Poly dict arithmetic
def padd(a, b):
    o = dict(a)
    for k, c in b.items(): o[k] = o.get(k, Fraction(0)) + c
    return {k: c for k, c in o.items() if c != 0}
def pmul(a, b):
    o = {}
    for (i1, j1, k1), c1 in a.items():
        for (i2, j2, k2), c2 in b.items():
            key = (i1+i2, j1+j2, k1+k2)
            o[key] = o.get(key, Fraction(0)) + c1 * c2
    return {k: c for k, c in o.items() if c != 0}
def pscale(a, s):
    return {k: c*s for k, c in a.items() if c*s != 0}

def verify_psd_exact(G):
    n = len(G)
    a = [row[:] for row in G]
    for k in range(n):
        pv = a[k][k]
        if pv < 0: return False
        if pv == 0:
            if any(a[k][j] != 0 for j in range(k+1, n)): return False
            continue
        for i in range(k+1, n):
            for j in range(i, n):
                val = a[i][j] - a[i][k]*a[k][j]/pv
                a[i][j] = val; a[j][i] = val
    return True

def poly_of_gram(basis_mons, G):
    # returns poly dict in 3-var exponents (basis_mons are 3-tuples)
    out = {}
    n = len(basis_mons)
    for i in range(n):
        for j in range(n):
            c = G[i][j]
            if c == 0: continue
            m = (basis_mons[i][0]+basis_mons[j][0], basis_mons[i][1]+basis_mons[j][1], basis_mons[i][2]+basis_mons[j][2])
            out[m] = out.get(m, Fraction(0)) + c
    return {k: v for k, v in out.items() if v != 0}

# block definitions: (mult_monom, exponents_full, constraint_mult_indices)
block_defs = [
    ({(0,0,0): Fraction(1)}, m_u3, []),
    ({(1,0,0): Fraction(1)}, m_u2, [1]),
    ({(0,1,0): Fraction(1)}, m_u2, [2]),
    ({(0,0,1): Fraction(1)}, m_u2, [3]),
    ({(1,1,0): Fraction(1)}, m_u1, [1, 2]),
    ({(0,1,1): Fraction(1)}, m_u1, [2, 3]),
    ({(1,0,1): Fraction(1)}, m_u1, [3, 1]),
]
assert len(block_defs) == len(slices)

found = None
for den_limit in [100, 300, 1000, 3000, 10000, 50000]:
    fv = {fc: Fraction(float(y_best[fc])).limit_denominator(den_limit) for fc in free}
    y_rat = solve_exact(fv)
    assert y_rat is not None, "exact solve failed!"
    # build Q_red and check PSD
    psd_ok = True
    min_diag = None
    q_reds = []
    for (nb_red, st, en) in slices:
        Q = [[Fraction(0)] * nb_red for _ in range(nb_red)]
        idx = st
        for ii in range(nb_red):
            for jj in range(ii, nb_red):
                Q[ii][jj] = y_rat[idx]; Q[jj][ii] = y_rat[idx]; idx += 1
        assert idx == en
        q_reds.append(Q)
        if not verify_psd_exact(Q):
            psd_ok = False
            break
    print(f"den_limit={den_limit}: PSD blocks = {psd_ok}", flush=True)
    if not psd_ok:
        continue
    # Verify full identity exactly: P == S0_full + sum mult*Sb_full + H*g0
    total = {}
    blocks_json = []
    for b_idx, ((mult_m, exps_full, c_midx), Q_red, (nb_red, _, _)) in enumerate(zip(block_defs, q_reds, slices)):
        # basis full exps = exps_full; reduced basis b_i = e_i - e_0 (i=1..nb_red)
        # T is (len(exps_full) x nb_red): column c (0-based) corresponds to b_{c+1} = m_{c+1} - m_0
        nfull = len(exps_full)
        T = [[Fraction(0)] * nb_red for _ in range(nfull)]
        for c in range(nb_red):
            T[c+1][c] = Fraction(1)
            T[0][c] = Fraction(-1)
        # G_full = T Q_red T^T
        G_full = [[Fraction(0)] * nfull for _ in range(nfull)]
        for i in range(nfull):
            for j in range(nfull):
                s = Fraction(0)
                for a in range(nb_red):
                    if T[i][a] == 0: continue
                    for b2 in range(nb_red):
                        if T[j][b2] != 0 and Q_red[a][b2] != 0:
                            s += T[i][a] * Q_red[a][b2] * T[j][b2]
                G_full[i][j] = s
        assert verify_psd_exact(G_full)
        q_poly = poly_of_gram(exps_full, G_full)
        term_poly = pmul(mult_m, q_poly)
        total = padd(total, term_poly)
        # nonconstant basis conversion: note Q_full already accounts for reduced basis, basis in JSON is exps_full (ordinary monomials!)
        basis_json = [list(e) for e in exps_full]
        gram_json = [[str(G_full[i][j]) for j in range(nfull)] for i in range(nfull)]
        blocks_json.append({"mult": c_midx, "basis": basis_json, "gram": gram_json})

    # H polynomial from tail coefficients
    h_start = sum(en - st for (_, st, en) in slices)
    h_poly = {}
    for i, hm in enumerate(H_monos):
        c = y_rat[h_start + i]
        if c != 0:
            h_poly[hm] = c
    total = padd(total, pmul(h_poly, g0))
    diff = padd(P, pscale(total, -1))
    print("exact identity residual terms:", len(diff), flush=True)
    if len(diff) != 0:
        print("identity mismatch!", list(diff.items())[:5], flush=True)
        continue

    # serialize P as string expression and certificate JSON
    def mono_str(m):
        parts = []
        for vname, e in zip(['u', 'v', 'w'], m):
            if e == 1: parts.append(vname)
            elif e > 1: parts.append(f"{vname}^{e}")
        return "*".join(parts) if parts else "1"
    p_terms = []
    for m, c in sorted(P.items(), key=lambda kv: (sum(kv[0]), kv[0]), reverse=True):
        if c > 0 and p_terms:
            p_terms.append(f" + {c if c != 1 or sum(m)==0 else ''}" + ("" if c == 1 and sum(m) > 0 else f"{mono_str(m)}" if c == 1 else ""))
        # simpler canonical below
    # build clean expression string: group positive and negative via string parts then join
    pieces = []
    for m, c in sorted(P.items(), key=lambda kv: (sum(kv[0]), kv[0])):
        cs = str(c)
        ms = mono_str(m)
        if cs == "1" and sum(m) > 0: body = ms
        elif cs == "-1" and sum(m) > 0: body = "-" + ms
        else: body = f"{cs}*{ms}" if sum(m) > 0 else cs
        pieces.append(body)
    expr = " + ".join(pieces).replace("+ -", "- ")

    eq_terms = []
    for hm in sorted(h_poly.keys()):
        eq_terms.append({"exp": list(hm), "coeff": str(h_poly[hm])})
    cert = {
        "schema": "psatz-v1",
        "description": "Positivstellensatz certificate for MSE Q2524918 normalized on sphere u^2+v^2+w^2=3 (equality at (1,1,1))",
        "blocks": blocks_json,
        "eq_mults": [{"constraint": 0, "terms": eq_terms}],
    }
    outdir = "D:/科研验证手段/dmvk/research/ineq_001/certificates"
    os.makedirs(outdir, exist_ok=True)
    with open(outdir + "/q2524918_psatz.json", "w", encoding="utf-8") as f:
        json.dump(cert, f, ensure_ascii=False)
    claim = f"{expr} >= 0 where u^2+v^2+w^2 = 3, u >= 0, v >= 0, w >= 0"
    with open(outdir + "/q2524918_claim.txt", "w", encoding="utf-8") as f:
        f.write(claim)
    # also save P for independent verification
    print("Claim length:", len(claim), "blocks:", len(blocks_json), "eq terms:", len(eq_terms), flush=True)
    found = True
    break

print("FOUND CERTIFICATE:", found)
