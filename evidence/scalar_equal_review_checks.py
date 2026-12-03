"""Independent review checks for the R = 1 split level (WholeSquareScalarRatio.md).

Coordinates: centered even triple X (index r, Lean evenP) and odd triple Y
(index c, Lean oddP); projective P^3 coordinates X0, X1, Y0, Y1.
"""
import sympy as sp
from itertools import combinations

X0, X1, Y0, Y1 = sp.symbols('X0 X1 Y0 Y1')
V = (X0, X1, Y0, Y1)
X = [X0, X1, -X0 - X1]
Y = [Y0, Y1, -Y0 - Y1]


def alt(u, v, w):
    return (u - v) * (u - w) * (v - w)


F = sp.expand(alt(*Y) - alt(*X))          # B_1 : V_o = V_e
print('B1 =', F)

# 1. B_1 is smooth: partials have only the trivial common zero.
grads = [sp.diff(F, v) for v in V]
sols = sp.solve_poly_system(grads, *V)
print('singular solutions of partials:', sols)

# 2. The nine mixed planes, matchings, residual conics.
def plane_sub(r, c):
    """Substitution putting the point on L_{rc} : Y_c = X_r."""
    if c == 0:
        return {Y0: X[r]}
    if c == 1:
        return {Y1: X[r]}
    return {Y1: -Y0 - X[r]}


def line_eqs(k):
    """ell_k : Y_c = X_{c+k}."""
    return [Y[c] - X[(c + k) % 3] for c in range(3)]


conics = {}
for r in range(3):
    for c in range(3):
        k = (r - c) % 3
        sub = plane_sub(r, c)
        fp = sp.factor_list(sp.expand(F.subs(sub)))
        factors = [(f, e) for f, e in fp[1]]
        lin = [f for f, e in factors if sp.Poly(f, *V).total_degree() == 1]
        quad = [f for f, e in factors if sp.Poly(f, *V).total_degree() == 2]
        mult = [e for f, e in factors]
        assert len(lin) == 1 and len(quad) == 1 and mult == [1, 1], factors
        q = quad[0]
        free = [v for v in V if v not in sub]
        M = sp.hessian(q, free) / 2
        det = sp.factor(M.det())
        irr = sp.factor_list(q, extension=sp.sqrt(-3))
        conics[(r, c)] = (k, sub, q, lin[0])
        print(f'L_{r}{c}: matching k={k}, line factor {lin[0]}, conic {sp.expand(q)}, det {det}, '
              f'factors over Q(sqrt-3) {len(irr[1])}')
        assert det != 0

# Check line factor really is ell_k (vanishes identically on ell_k).
s, t = sp.symbols('s t')
for (r, c), (k, sub, q, lin) in conics.items():
    # parametrise ell_k by X0 = s, X1 = t
    pt = {X0: s, X1: t, Y0: X[(0 + k) % 3].subs({X0: s, X1: t}), Y1: X[(1 + k) % 3].subs({X0: s, X1: t})}
    assert sp.expand(lin.subs(pt)) == 0, (r, c)
    assert sp.expand(q.subs(pt)) != 0, (r, c)          # conic does not contain ell_k
print('line factors are the permutation lines; conics do not contain them')


def line_param(eqs):
    sol = sp.solve(eqs, V, dict=True)
    assert len(sol) == 1
    sol = sol[0]
    free = [v for v in V if v not in sol]
    assert len(free) == 2
    return sol, free


points = {}
for p, q2 in combinations(conics, 2):
    kp, subp, Qp, _ = conics[p]
    kq, subq, Qq, _ = conics[q2]
    if kp == kq:
        continue
    Lp = Y[p[1]] - X[p[0]]
    Lq = Y[q2[1]] - X[q2[0]]
    sol, free = line_param([Lp, Lq])
    a, b = free
    full = {v: sol.get(v, v) for v in V}
    qa = sp.expand(Qp.subs(full))
    qb = sp.expand(Qq.subs(full))
    g = sp.gcd(sp.Poly(qa, a, b), sp.Poly(qb, a, b))
    assert g.total_degree() == 1, (p, q2, g)
    # solve the linear form for the projective point
    coeffs = g.as_expr()
    ca, cb = sp.Poly(coeffs, a, b).coeff_monomial(a), sp.Poly(coeffs, a, b).coeff_monomial(b)
    av, bv = -cb, ca
    vec = [sp.simplify(full[v].subs({a: av, b: bv})) for v in V]
    assert any(x != 0 for x in vec)
    assert sp.simplify(F.subs(dict(zip(V, vec)))) == 0
    # normalise
    piv = next(x for x in vec if x != 0)
    vec = tuple(sp.nsimplify(sp.simplify(x / piv)) for x in vec)
    points[(p, q2)] = vec

print('number of crossing pairs:', len(points))
distinct = set(points.values())
print('distinct crossing points:', len(distinct))


def on_conic(vec, key):
    k, sub, Q, _ = conics[key]
    r, c = key
    pt = dict(zip(V, vec))
    if sp.simplify((Y[c] - X[r]).subs(pt)) != 0:
        return False
    return sp.simplify(Q.subs(pt)) == 0


for vec in sorted(distinct, key=str):
    through = [key for key in conics if on_conic(vec, key)]
    xs = [sp.simplify(x.subs(dict(zip(V, vec)))) for x in X]
    ys = [sp.simplify(y.subs(dict(zip(V, vec)))) for y in Y]
    print('point', vec, 'X', xs, 'Y', ys, 'on conics', through)
    assert len(through) == 2

# 3. Inertia independence for any two distinct cells is combinatorial (Lean file).

# 4. Pencil coordinate and orientation from the six-point model.
x = sp.symbols('x0:3')
tau = [0, 1, None]


def diff(xi, j):
    return xi - tau[j] if tau[j] is not None else sp.Integer(1)


E = [sp.expand(sp.prod([diff(x[i], (r + i) % 3) for i in range(3)])) for r in range(3)]
O = [sp.expand(sp.prod([diff(x[i], (c - i) % 3) for i in range(3)])) for c in range(3)]
print('even scores', E, 'odd scores', O)
assert sp.expand(sum(E) - sum(O)) == 0
for k in range(3):
    rows = [(r, (r - k) % 3) for r in range(3)]
    Ls = [sp.factor(O[c] - E[r]) for r, c in rows]
    print(f'matching k={k}:', Ls)
evenV = alt(x[0] * (x[1] - 1), (x[0] - 1) * x[2], x[1] * (x[2] - 1))
oddV = alt(x[0] * (x[2] - 1), (x[0] - 1) * x[1], (x[1] - 1) * x[2])
assert sp.expand(alt(*E) - evenV) == 0 and sp.expand(alt(*O) - oddV) == 0
print('evenV/oddV are the Vandermondes of the six-point scores')

# 5. Lean configuration map versus parityV, with symbolic additive arrays.
al = sp.symbols('a0:3')
be = sp.symbols('b0:3')
cval = [[al[i] + be[j] for j in range(3)] for i in range(3)]
c1 = cval[0][0] - cval[0][1]
c2 = cval[0][0] - cval[0][2]
conf = [cval[i][0] * (c1 - c2) / ((cval[i][0] - c2) * c1) for i in range(3)]
evenP3 = [cval[0][r] * cval[1][(r + 1) % 3] * cval[2][(r + 2) % 3] for r in range(3)]
oddP3 = [cval[0][c] * cval[1][(c - 1) % 3] * cval[2][(c - 2) % 3] for c in range(3)]
kappa = sp.prod([al[i] + be[2] for i in range(3)]) * \
    ((be[0] - be[1]) / (be[2] - be[1])) * ((be[0] - be[1]) / (be[2] - be[0]))
subs = dict(zip(x, conf))
for r in range(3):
    assert sp.simplify(evenP3[r] - kappa * E[r].subs(subs)) == 0
    assert sp.simplify(oddP3[r] - kappa * O[r].subs(subs)) == 0
print('Lean configuration: every cubed transversal = kappa * six-point score, same kappa')

# 6. Double ties for every constant coordinate.
w = sp.Rational(-1, 2) + sp.sqrt(-3) / 2
assert sp.simplify(w**2 + w + 1) == 0
tt = sp.symbols('t')


def u(z):
    return (z + w) / (z + w**2)


for cc in (1, w, w**2):
    const = sp.solve(sp.Eq(u(sp.Symbol('z')), -1 / cc), sp.Symbol('z'))
    assert len(const) == 1
    const = sp.nsimplify(sp.simplify(const[0]))
    partner = sp.solve(sp.Eq(u(sp.Symbol('z')) * u(tt), cc), sp.Symbol('z'))
    assert len(partner) == 1
    partner = sp.simplify(partner[0])
    print('c =', sp.simplify(cc), 'constant mark', const, 'partner', partner)
    for k in range(3):
        for order in (0, 1):
            vals = [None] * 3
            vals[k] = const
            a_, b_ = (tt, partner) if order == 0 else (partner, tt)
            vals[(k + 1) % 3] = a_
            vals[(k + 2) % 3] = b_
            sub = dict(zip(x, vals))
            ev = sp.simplify(evenV.subs(sub))
            od = sp.simplify(oddV.subs(sub))
            assert ev == 0 and od == 0, (cc, k, order, ev, od)
print('every one-constant elliptic translate lies in the double-tie locus')

# 7. Residual equation equals the product relation.
lhs = sp.expand((x[0] + w) * (x[1] + w) * (x[2] + w) + (x[0] + w**2) * (x[1] + w**2) * (x[2] + w**2))
rhs = 2 * x[0] * x[1] * x[2] - (x[0] * x[1] + x[0] * x[2] + x[1] * x[2]) - sum(x) + 2
assert sp.simplify(lhs - rhs) == 0
assert sp.expand(oddV - evenV + alt(*x) * rhs) == 0
print('oddV - evenV = -alt(x) * (u0 u1 u2 + 1) * prod(x_i + w^2)')
print('ALL CHECKS PASSED')
