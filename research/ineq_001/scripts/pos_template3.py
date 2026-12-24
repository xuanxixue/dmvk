import numpy as np, time, pickle
from fractions import Fraction

exec(open('D:/dmvktools/ml_smoke/gram_schmudge.py').read().split("monos6 = []")[0])
g0 = {(2,0,0): Fraction(1), (0,2,0): Fraction(1), (0,0,2): Fraction(1), (0,0,0): Fraction(-3)}

# Monomials of degree <= d in 3 vars
def monos_upto(d):
    out = []
    for s in range(d+1):
        for i in range(s+1):
            for j in range(s-i+1):
                out.append((i, j, s-i-j))
    return out

def build_block_cols(exponents, mult_monom):
    # Basis polynomials: b_i - b_0 (vanish at (1,1,1) since exponents are nonconstant except b_0=1!)
    # If b_0 = (0,0,0) = constant 1, then b_i - b_0 = m_i - 1, all vanish at (1,1,1)!
    cols = []
    for i in range(1, len(exponents)):
        for j in range(i, len(exponents)):
            mult = Fraction(2) if i != j else Fraction(1)
            b_i = {exponents[i]: 1, exponents[0]: -1}
            b_j = {exponents[j]: 1, exponents[0]: -1}
            col = pscale(pmul(b_i, b_j), mult)
            col = pmul(col, mult_monom)
            cols.append(col)
    return cols

m_u3 = monos_upto(3) # 20 monomials, m[0] = (0,0,0) = 1
m_u2 = monos_upto(2) # 10 monomials, m[0] = 1

cols_list = []
slices = []
cur = 0
# S0 block: nonhomogeneous deg<=3 basis -> covers degrees 0,2,4,6
c0 = build_block_cols(m_u3, one)
cols_list.extend(c0); slices.append((len(m_u3)-1, cur, cur+len(c0))); cur += len(c0)
# Su, Sv, Sw blocks: basis deg<=2 -> covers degrees 1,3,5 when multiplied by u,v,w
for vm in [u, v, w]:
    cc = build_block_cols(m_u2, vm)
    cols_list.extend(cc); slices.append((len(m_u2)-1, cur, cur+len(cc))); cur += len(cc)
# pair blocks uv, vw, wu with basis deg<=1 (4 monomials: 1,u,v,w) -> covers even degrees 2,4 (times pair -> degree 2..4)
m_u1 = monos_upto(1) # 4 monomials
for pm in [pmul(u,v), pmul(v,w), pmul(w,u)]:
    cc = build_block_cols(m_u1, pm)
    cols_list.extend(cc); slices.append((len(m_u1)-1, cur, cur+len(cc))); cur += len(cc)

# H free degree 4 -> H*g0 degree <= 6
H_monos = monos_upto(4) # 35 monomials (including low degrees!)
h_start = len(cols_list)
for hm in H_monos:
    cols_list.append(pmul({hm: Fraction(1)}, g0))
h_end = len(cols_list)

# Monomial universe: degrees <= 6 only (no 7/8 degree overflow since H is deg <=4 and g0 deg 2)
monos6 = sorted([m for m in monos_upto(6)], key=lambda m: (sum(m), m))
midx = {m: i for i, m in enumerate(monos6)}
b_t = np.zeros(len(monos6))
for m, c in P.items():
    if m in midx: b_t[midx[m]] = float(c)
A = np.zeros((len(monos6), len(cols_list)))
for ci, col in enumerate(cols_list):
    for m, c in col.items():
        if m in midx: A[midx[m], ci] = float(c)
        else: print("WARNING overflow mono", m)

Aa = A; ba = b_t
sol = np.linalg.lstsq(Aa, ba, rcond=None)[0]
print("params:", Aa.shape[1], "eqs:", Aa.shape[0], "rank:", np.linalg.matrix_rank(Aa))
print("initial linear residual:", np.linalg.norm(ba - Aa @ sol), flush=True)

def y_to_Sred(y, st, nb_red):
    S = np.zeros((nb_red, nb_red))
    idx = st
    for ii in range(nb_red):
        for jj in range(ii, nb_red):
            S[ii, jj] = y[idx]; S[jj, ii] = y[idx]; idx += 1
    return S

def Sred_to_y(S, y_t, st, nb_red):
    y = y_t.copy()
    idx = st
    for ii in range(nb_red):
        for jj in range(ii, nb_red):
            y[idx] = S[ii, jj]; idx += 1
    return y

def proj_affine(y):
    y = y.copy()
    for _ in range(2):
        y += np.linalg.lstsq(Aa, ba - Aa @ y, rcond=None)[0]
    return y

y = proj_affine(np.zeros(len(cols_list)))
t0 = time.time()
best_score = 1e18; best_y = None
for it in range(4000):
    yp = y.copy()
    for (nb_red, st, en) in slices:
        S = y_to_Sred(y, st, nb_red)
        vals, vecs = np.linalg.eigh(S)
        vals = np.maximum(vals, 0.0)
        Sp = (vecs*vals) @ vecs.T
        yp = Sred_to_y(Sp, yp, st, nb_red)
    yn = proj_affine(yp)
    res = np.linalg.norm(Aa @ yn - ba)
    neg2 = 0.0; min_ev = 1e9
    for (nb_red, st, en) in slices:
        evs = np.linalg.eigvalsh(y_to_Sred(yn, st, nb_red))
        min_ev = min(min_ev, evs[0])
        neg2 += np.sum(np.minimum(evs, 0)**2)
    score = res + np.sqrt(neg2)
    if score < best_score:
        best_score = score; best_y = yn.copy()
    if it % 200 == 0:
        print(f"it {it:4d} ({time.time()-t0:.1f}s): res={res:.3e}, min_eig={min_ev:.3e}, neg={np.sqrt(neg2):.3e}", flush=True)
    y = yn
    if res < 1e-10 and min_ev > 1e-7:
        print("STRICT FEASIBLE FOUND!", it, flush=True)
        break

np.save('D:/dmvktools/ml_smoke/pos3_y.npy', best_y)
with open('D:/dmvktools/ml_smoke/pos3_meta.pkl', 'wb') as f:
    pickle.dump({'slices': slices, 'cols_list': cols_list, 'h_start': h_start, 'h_end': h_end, 'm_u3': m_u3, 'm_u2': m_u2, 'm_u1': m_u1, 'P': P}, f)
print("best score:", best_score)
