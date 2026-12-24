# Pure Python stdlib verifier for the MSE Q2524918 Positivstellensatz certificate.
# Checks: (1) every Gram matrix is exactly PSD via rational Gaussian elimination;
#         (2) N - 3D = sum_b mult_b * (v^T G_b v) + H * (u^2+v^2+w^2-3) exactly.
# Usage: python standalone_verify.py q2524918_psatz_clean.json
import json, sys
from fractions import Fraction as F

def poly_mul(a, b):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            m = tuple(x + y for x, y in zip(ma, mb))
            out[m] = out.get(m, F(0)) + ca * cb
    return {m: c for m, c in out.items() if c}

def poly_add(a, b):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, F(0)) + c
    return {m: c for m, c in out.items() if c}

def psd_exact(G):
    a = [[F(str(x)) for x in row] for row in G]
    n = len(a)
    for k in range(n):
        piv = next((i for i in range(k, n) if a[i][i] != 0), None)
        if piv is None:
            # PSD matrix with zero remaining diagonal must have zero remaining rows
            return all(a[i][j] == 0 for i in range(k, n) for j in range(k, n))
        if a[piv][k] < 0:
            return False
        a[k], a[piv] = a[piv], a[k]
        for r in a:  # also swap columns to keep symmetry
            r[k], r[piv] = r[piv], r[k]
        pv = a[k][k]
        if pv < 0:
            return False
        for i in range(k + 1, n):
            f = a[i][k] / pv
            for j in range(i, n):
                a[i][j] = a[j][i] = a[i][j] - f * a[k][j]
    return True

cert = json.load(open(sys.argv[1], encoding="utf-8"))
# Variables are (u, v, w) via explicit "vars" field; map exponent tuples accordingly.
vpos = {name: i for i, name in enumerate(cert.get("vars", ["u", "v", "w"]))}
order = [vpos["u"], vpos["v"], vpos["w"]]
total = {}
for b in cert["blocks"]:
    assert psd_exact(b["gram"]), "Non-PSD Gram block!"
    mb = b["mult"]
    # constraint order in `where u^2+v^2+w^2 = 3, u >= 0, v >= 0, w >= 0`:
    # index 0 is the equality constraint; nonnegative indices are 1: u, 2: v, 3: w.
    cm = {(0, 0, 0): F(1)}
    for cidx in mb:
        exp = {(1, 0, 0): F(1)} if cidx == 1 else {(0, 1, 0): F(1)} if cidx == 2 else {(0, 0, 1): F(1)}
        cm = poly_mul(cm, exp)
    q = {}
    basis = [tuple(e[i] for i in order) for e in b["basis"]]
    for i in range(len(basis)):
        for j in range(len(basis)):
            c = F(str(b["gram"][i][j]))
            m = tuple(x + y for x, y in zip(basis[i], basis[j]))
            q[m] = q.get(m, F(0)) + c
    total = poly_add(total, poly_mul(cm, q))

for em in cert["eq_mults"]:
    assert em["constraint"] == 0  # equality constraint u^2+v^2+w^2 = 3
    h = {tuple(e["exp"][i] for i in order): F(e["coeff"]) for e in em["terms"]}
    g0 = {(2, 0, 0): F(1), (0, 2, 0): F(1), (0, 0, 2): F(1), (0, 0, 0): F(-3)}
    total = poly_add(total, poly_mul(h, g0))

# Left-hand side: common denominator D=(1+vw)(1+wu)(1+uv), numerator N - 3D.
# Compute N directly from g = (u+v)/(1+vw) + (v+w)/(1+wu) + (w+u)/(1+uv):
# N = (u+v)(1+wu)(1+uv) + (v+w)(1+uv)(1+vw) + (w+u)(1+vw)(1+wu).
def mono(u=0, v=0, w=0, c=1): return {(u, v, w): F(c)}
one = mono()
d_vw = poly_add(one, mono(v=1, w=1))
d_wu = poly_add(one, mono(w=1, u=1))
d_uv = poly_add(one, mono(u=1, v=1))
D = poly_mul(poly_mul(d_vw, d_wu), d_uv)
N = poly_add(poly_add(
    poly_mul(poly_add(mono(u=1), mono(v=1)), poly_mul(d_wu, d_uv)),
    poly_mul(poly_add(mono(v=1), mono(w=1)), poly_mul(d_uv, d_vw))),
    poly_mul(poly_add(mono(w=1), mono(u=1)), poly_mul(d_vw, d_wu)))
P = poly_add(N, {m: -3 * c for m, c in D.items()})
assert P == total, f"Identity mismatch: {len(P)} vs {len(total)} terms"
print("VERIFIED: exact rational Positivstellensatz identity and all 7 Gram blocks PSD.")
