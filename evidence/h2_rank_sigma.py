"""Split the (1-zeta)-Selmer group of J(H2) over Q(zeta) into complex-conjugation eigenspaces."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import zeta_descent as zd
from zeta_descent import rank, kernel, econj

curves = zd.genus10_factors()
idx = int(sys.argv[1]) if len(sys.argv) > 1 else 1
C = curves[idx]
dim, sel, gens = zd.selmer(C, verbose=False)
print(C.label, "dim Sel", dim)
print("gens:", gens)
ng, m = len(gens), C.n - 1
# sigma on generator exponents: class of sigma(g) expressed in generators
def sig_gen(g):
    v = [0] * ng
    if g == zd.ZETA:
        v[gens.index(zd.ZETA)] = 2
    elif g == zd.LAM:            # sigma(lambda) = 1 - zeta^2 = -zeta^2 * lambda
        v[gens.index(zd.LAM)] = 1; v[gens.index(zd.ZETA)] = 2
    elif g[1] == 0:              # rational inert prime
        v[gens.index(g)] = 1
    else:
        c = econj(g)
        if c in gens:
            v[gens.index(c)] = 1
        else:                    # conj differs from listed generator by a unit; find it
            for j, h in enumerate(gens):
                if h[1] != 0 and zd.enorm(h) == zd.enorm(g) and h != g:
                    # c = u*h with u unit; u = c/h
                    u = zd.ediv(c, h)
                    assert u is not None
                    # u in {+-1, +-zeta, +-zeta^2}: exponent of zeta
                    for e in range(3):
                        z = zd.epow(zd.ZETA, e)
                        if u == z or u == (-z[0], -z[1]):
                            v[j] = 1; v[gens.index(zd.ZETA)] = e
                    break
    return v
S = []  # matrix of sigma on variable space (coordinate c, generator g)
nvar = m * ng
cols = []
for c in range(m):
    for gi, g in enumerate(gens):
        sv = sig_gen(g)
        col = [0] * nvar
        for j in range(ng):
            col[c * ng + j] = sv[j]
        cols.append(col)
def apply(vec):
    out = [0] * nvar
    for i, a in enumerate(vec):
        if a:
            for j in range(nvar):
                out[j] = (out[j] + a * cols[i][j]) % 3
    return out
# check sigma preserves Sel
selrows = [list(v) for v in sel]
for v in selrows:
    assert rank(selrows + [apply(v)], nvar) == len(selrows), "sigma does not preserve Sel"
plus = [[(a + b) * 2 % 3 for a, b in zip(v, apply(v))] for v in selrows]   # (v + sigma v)/2
minus = [[(a - b) * 2 % 3 for a, b in zip(v, apply(v))] for v in selrows]
rp, rm = rank(plus, nvar), rank(minus, nvar)
print("dim Sel^+ =", rp, " dim Sel^- =", rm)
# torsion images
tors = []
for i in range(m):
    # global torsion class of P_i - P_inf: coordinates a_i - a_j for j != i; own coordinate from product relation
    pass
def name(v):
    out = []
    for c in range(m):
        parts = [f"{gens[j]}^{v[c*ng+j]}" for j in range(ng) if v[c*ng+j]]
        out.append("*".join(parts) or "1")
    return " | ".join(out)
from zeta_descent import rref
for label, sp in (("+", plus), ("-", minus)):
    red, _ = rref(sp, nvar)
    for r in red:
        print(label, name(r))
