"""Emit Lean certificate text for the split cubic B_1 (plane factorizations, crossings)."""
import sympy as sp
from itertools import combinations

X0, X1, Y0, Y1 = sp.symbols('X0 X1 Y0 Y1')
V = (X0, X1, Y0, Y1)
X = [X0, X1, -X0 - X1]
Y = [Y0, Y1, -Y0 - Y1]


def alt(u, v, w):
    return (u - v) * (u - w) * (v - w)


F = sp.expand(alt(*Y) - alt(*X))


def plane_sub(r, c):
    if c == 0:
        return {Y0: X[r]}
    if c == 1:
        return {Y1: X[r]}
    return {Y1: -Y0 - X[r]}


def lean(e):
    s = sp.sstr(sp.expand(e))
    return s.replace('**', '^')


out = []
conics = {}
for r in range(3):
    for c in range(3):
        sub = plane_sub(r, c)
        restricted = sp.expand(F.subs(sub))
        const, facs = sp.factor_list(restricted)
        lin = [f for f, e in facs if sp.Poly(f, *V).total_degree() == 1][0]
        quad = [f for f, e in facs if sp.Poly(f, *V).total_degree() == 2][0]
        assert sp.expand(const * lin * quad - restricted) == 0
        conics[(r, c)] = (sub, lin, quad, const)
        (var, val), = sub.items()
        out.append(f'-- L_{r}{c}: {var} := {lean(val)}; constant {const}')
        out.append(f'  | {r}, {c} => {lean(quad)}')
        out.append(f'  -- line {lean(lin)}')

points = {}
for p, q in combinations(sorted(conics), 2):
    kp, kq = (p[0] - p[1]) % 3, (q[0] - q[1]) % 3
    if kp == kq:
        continue
    eqs = [Y[p[1]] - X[p[0]], Y[q[1]] - X[q[0]], conics[p][2], conics[q][2]]
    sols = sp.solve(eqs + [X0 - 1], V, dict=True)
    assert len(sols) == 1, (p, q, sols)
    s = sols[0]
    pt = tuple(s[v] for v in V)
    points[(p, q)] = pt
print('\n'.join(out))
print('POINTS')
for (p, q), pt in points.items():
    print(f'  (({pt[0]}, {pt[1]}, {pt[2]}, {pt[3]}), ({p[0]}, {p[1]}), ({q[0]}, {q[1]})),')
print('count', len(points), 'distinct', len(set(points.values())))
