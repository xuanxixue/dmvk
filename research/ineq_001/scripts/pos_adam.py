import numpy as np, time, pickle

src = open('D:/dmvktools/ml_smoke/pos_template3.py').read().split("y = proj_affine(np.zeros(len(cols_list)))")[0]
ns = {}
exec(src, ns)
P = ns['P']
padd, pmul, pscale, monos_upto = ns['padd'], ns['pmul'], ns['pscale'], ns['monos_upto']
one, u, v, w = ns['one'], ns['u'], ns['v'], ns['w']
g0 = ns['g0']
u3 = monos_upto(3)

def make_template(s0_d, s1_d, pair_d, h_d):
    cols = []; sls = []; cur = 0
    def bcols(exps, mult_m):
        out = []
        for i in range(1, len(exps)):
            for j in range(i, len(exps)):
                m = 2 if i != j else 1
                bi = {exps[i]: 1, exps[0]: -1}
                bj = {exps[j]: 1, exps[0]: -1}
                out.append(pscale(pmul(bi, bj), m) if mult_m is one or mult_m == {(0,0,0):1} else pscale(pmul(pmul(bi,bj), mult_m), m))
        return out
    # simpler direct mul
    def bcols2(exps, mult_m):
        out = []
        for i in range(1, len(exps)):
            for j in range(i, len(exps)):
                m = Fraction(2) if i != j else Fraction(1)
                from fractions import Fraction as F
                m = F(2) if i != j else F(1)
                bi = {exps[i]: F(1), exps[0]: F(-1)}
                bj = {exps[j]: F(1), exps[0]: F(-1)}
                col = pscale(pmul(bi, bj), m)
                col = pmul(col, mult_m)
                out.append(col)
        return out
    c = bcols2(monos_upto(s0_d), one)
    cols.extend(c); sls.append((len(monos_upto(s0_d))-1, cur, cur+len(c))); cur += len(c)
    for vm in [u, v, w]:
        c = bcols2(monos_upto(s1_d), vm)
        cols.extend(c); sls.append((len(monos_upto(s1_d))-1, cur, cur+len(c))); cur += len(c)
    for pm in [pmul(u,v), pmul(v,w), pmul(w,u)]:
        c = bcols2(monos_upto(pair_d), pm)
        cols.extend(c); sls.append((len(monos_upto(pair_d))-1, cur, cur+len(c))); cur += len(c)
    hs = cur
    Hm = monos_upto(h_d)
    for hm in Hm:
        cols.append(pmul({hm: Fraction(1)}, g0))
    he = len(cols)
    monos = sorted([m for m in monos_upto(8)], key=lambda m: (sum(m), m))
    # keep only <= maxdeg present in cols or P
    maxdeg = max(max(sum(m) for col in cols for m in col), max(sum(m) for m in P))
    monos = [m for m in monos if sum(m) <= maxdeg]
    midx = {m: i for i, m in enumerate(monos)}
    bt = np.zeros(len(monos))
    for m, c in P.items(): bt[midx[m]] = float(c)
    A = np.zeros((len(monos), len(cols)))
    for ci, col in enumerate(cols):
        for m, c in col.items():
            if m in midx: A[midx[m], ci] = float(c)
    return A, bt, sls, cols, hs, he, Hm

from fractions import Fraction
for name, cfg in [("base(3,2,1,H4)", (3,2,1,4)), ("medium(3,3,2,H4)", (3,3,2,4)), ("large(4,3,2,H4)", (4,3,2,4))]:
    A, ba, sls, cols, hs, he, Hm = make_template(*cfg)
    y0 = np.linalg.lstsq(A, ba, rcond=None)[0]
    lin_res = np.linalg.norm(A @ y0 - ba)
    U, s, Vt = np.linalg.svd(A, full_matrices=True)
    rk = int(np.sum(s > 1e-10*s[0]))
    Nn = Vt[rk:].T
    print(f"=== {name}: params={A.shape[1]} eqs={A.shape[0]} rank={rk} nullity={Nn.shape[1]} lin_res={lin_res:.2e} ===", flush=True)

    # precompute index maps per block for fast matrix assemble and gradient extraction
    block_maps = []
    for (nb, st, en) in sls:
        ii, jj, idxs = [], [], []
        k = st
        for a in range(nb):
            for b in range(a, nb):
                ii.append(a); jj.append(b); idxs.append(k); k += 1
        block_maps.append((nb, np.array(ii), np.array(jj), np.array(idxs)))

    def loss_and_grad(z):
        y = y0 + Nn @ z
        loss = 0.0
        gy = np.zeros_like(y)
        min_ev_all = 1e9
        margin = 1e-4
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
                # accumulate into gy (non-diagonal gets factor 2 because both (i,j) and (j,i) are driven by same param)
                off = ii != jj
                vals = Lgrad[ii, jj].copy()
                vals[off] *= 2.0
                # multiple entries map to distinct idxs (symmetric upper-tri unique), so direct assign is exact
                gy[idxs] += vals
                loss += float(np.sum((ev[mask]-margin)**2))
        gz = Nn.T @ gy
        return loss, gz, min_ev_all

    rng = np.random.default_rng(42)
    best_min = -1e9; best_z = None
    for restart in range(4):
        z = (rng.normal(scale=0.02, size=Nn.shape[1]) if restart > 0 else np.zeros(Nn.shape[1]))
        m_adam = np.zeros_like(z); v_adam = np.zeros_like(z)
        lr = 0.03
        for it in range(1, 3001):
            loss, g, min_ev = loss_and_grad(z)
            if min_ev > best_min:
                best_min = min_ev; best_z = z.copy()
            if min_ev > 5e-3:
                print(f"STRICT FEASIBLE! restart={restart} it={it} min_eig={min_ev:.5e}", flush=True)
                break
            m_adam = 0.9*m_adam + 0.1*g
            v_adam = 0.999*v_adam + 0.001*(g*g)
            mh = m_adam/(1-0.9**it); vh = v_adam/(1-0.999**it)
            z -= lr * mh / (np.sqrt(vh) + 1e-8)
            if it % 300 == 0:
                print(f"  r{restart} it {it}: loss={loss:.3e} min_eig={min_ev:.4e} best_min={best_min:.4e}", flush=True)
        if best_min > 5e-3:
            break
    print(f"RESULT {name}: best_min_eig = {best_min:.6e}", flush=True)
    ybest = y0 + Nn @ best_z
    np.save(f"D:/dmvktools/ml_smoke/adam_{name}_y.npy", ybest)
    with open(f"D:/dmvktools/ml_smoke/adam_{name}_meta.pkl", "wb") as f:
        pickle.dump({"sls": sls, "cols": cols, "hs": hs, "he": he, "Hm": Hm, "cfg": cfg, "min_eig": best_min}, f)
