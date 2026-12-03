"""Tangent-chord test at the base point for the type-a twisted classes.

For beta in Z[w] and rational starts c with c^3 + beta a cube in Z[w], the twisted row
cubic conj(beta) y^3 - beta conj(y)^3 = (conj(beta)-beta) x^3 (y = u + v w) has the
base point O = (1:1:0).  Report collinearity of each pair of starts with O and which
start (if any) is the tangent point at O.
"""
from fractions import Fraction as Fr
import sympy as sp

x, u, v = sp.symbols("x u v")
W = sp.Rational(-1, 2) + sp.sqrt(-3) / 2


def mulK(a, b):  # (a0 + a1 w)(b0 + b1 w), w^2 = -1 - w
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def cubeK(a):
    return mulK(mulK(a, a), a)


def root(target, box=400):
    for a in range(-box, box + 1):
        for b in range(-box, box + 1):
            if cubeK((a, b)) == target:
                return (a, b)
    return None


def curve(b0, b1):
    beta = b0 + b1 * W
    betab = b0 + b1 * sp.conjugate(W)
    Y = u + v * W
    Yb = u + v * sp.conjugate(W)
    F = sp.nsimplify(sp.expand(sp.simplify((betab * Y**3 - beta * Yb**3) / (betab - beta) - x**3)))
    den = sp.lcm([sp.fraction(c)[1] for c in sp.Poly(F, x, u, v).coeffs()])
    return sp.expand(F * den)


def det(P, Q, S):
    return sp.Matrix([P, Q, S]).det()


for name, (b0, b1), cs in [("D_beta (section 3)", (-1584, -720), [-2, 10, 17]),
                           ("type-a class 1", (6912, -5760), [-20, -34, 4]),
                           ("type-a class 2", (155648, 195840), [76, -44, 34])]:
    F = curve(b0, b1)
    grad = [sp.diff(F, s) for s in (x, u, v)]
    O = (1, 1, 0)
    pts = {}
    for c in cs:
        r = root((c**3 + b0, b1))
        pts[c] = (c, r[0], r[1]) if r else None
    print(name, "F =", F)
    for c, P in pts.items():
        ok = P is not None and F.subs(dict(zip((x, u, v), P))) == 0
        tang = None if P is None else sum(g.subs(dict(zip((x, u, v), O))) * a for g, a in zip(grad, P))
        print(f"  start c={c}: root={P} on_curve={ok} tangent_at_O={tang == 0}")
    cl = sorted(pts)
    for i in range(3):
        for j in range(i + 1, 3):
            P, Q = pts[cl[i]], pts[cl[j]]
            if P and Q:
                print(f"  det(O, P{cl[i]}, P{cl[j]}) =", det(O, P, Q))
