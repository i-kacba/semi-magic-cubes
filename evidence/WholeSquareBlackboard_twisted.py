"""Adversarial control: the Galois-twisted gap curve D_beta of eisenstein_rationality.md §3.

beta = -1584 - 720w (w^2+w+1=0).  Rational starts c in {-2, 10, 17} have
c^3 + beta = y^3 with y in Q(w); the twisted row cubic is
    conj(beta) y^3 - beta conj(y)^3 = (conj(beta) - beta) x^3,
written over Q in coordinates (x, u, v) with y = u + v w.  It has O = (1,1,0).
We test whether the three rational starts are dependent in its Mordell-Weil group.
"""
import math
from fractions import Fraction as Fr

import sympy as sp

from WholeSquareBlackboard_rowcubic import norm, dot

x, u, v = sp.symbols("x u v")
w = sp.Rational(-1, 2) + sp.sqrt(-3) / 2
beta = -1584 - 720 * w
betab = -1584 - 720 * sp.conjugate(w)
Y = u + v * w
Yb = u + v * sp.conjugate(w)
Fexpr = sp.expand(sp.simplify((betab * Y**3 - beta * Yb**3) / (betab - beta) - x**3))
Fexpr = sp.nsimplify(sp.expand(Fexpr))
den = sp.lcm([sp.fraction(c)[1] for c in sp.Poly(Fexpr, x, u, v).coeffs()])
Fexpr = sp.expand(Fexpr * den)
print("F(x,u,v) =", Fexpr)
poly = sp.Poly(Fexpr, x, u, v)
terms = [(tuple(m), int(c)) for m, c in zip(poly.monoms(), poly.coeffs())]
gterms = []
for k in range(3):
    gk = sp.Poly(sp.diff(Fexpr, (x, u, v)[k]), x, u, v)
    gterms.append([(tuple(m), int(c)) for m, c in zip(gk.monoms(), gk.coeffs())])


def ev(ts, P):
    s = 0
    for m, c in ts:
        t = c
        for a, e in zip(P, m):
            t *= a**e
        s += t
    return s


def F(P):
    return ev(terms, P)


def grad(P):
    return tuple(ev(g, P) for g in gterms)


def third(P, Q):
    P, Q = norm(P), norm(Q)
    if P != Q:
        B = dot(grad(P), Q)
        C = dot(grad(Q), P)
        return norm(tuple(C * a - B * b for a, b in zip(P, Q)))
    g = grad(P)
    for Q2 in [(g[1], -g[0], 0), (g[2], 0, -g[0]), (0, g[2], -g[1])]:
        if any(Q2) and norm(Q2) != P:
            break
    C = dot(grad(Q2), P)
    D = F(Q2)
    return norm(tuple(D * a - C * b for a, b in zip(P, Q2)))


O = (1, 1, 0)
assert F(O) == 0
Op = third(O, O)


def neg(P):
    return third(P, Op)


def add(P, Q):
    return third(third(P, Q), O)


def mul(n, P):
    if n == 0:
        return O
    if n < 0:
        return mul(-n, neg(P))
    R = None
    B = P
    while n:
        if n & 1:
            R = B if R is None else add(R, B)
        B = add(B, B)
        n >>= 1
    return R


pts = {c: norm(pt) for c, pt in {-2: (-2, -12, -2), 10: (10, -10, -4), 17: (17, -16, -15)}.items()}
for c, P in pts.items():
    print(c, P, "on curve:", F(P) == 0)

T = norm((1, 0, 1))  # y = w  ->  (x,u,v) = (1,0,1)
print("T=(1:w:w^2) on curve:", F(T) == 0, " 3T == O:", mul(3, T) == norm(O))


def hhat(P, k=5):
    Q = P
    for _ in range(k):
        Q = add(Q, Q)
    return math.log(max(abs(c) for c in Q)) / 4**k

H = {c: hhat(P) for c, P in pts.items()}
print("approx heights:", H)
A, B, C = pts[-2], pts[10], pts[17]
print("approx <A,B>:", (hhat(add(A, B)) - H[-2] - H[10]) / 2)
# search small relations a*A + b*B + c*C in {O, T, 2T}
targets = {norm(O), T, mul(2, T)}
found = []
cache = {}
for a in range(-6, 7):
    for b in range(-6, 7):
        for cc in range(-6, 7):
            if (a, b, cc) == (0, 0, 0):
                continue
            R = add(add(mul(a, A), mul(b, B)), mul(cc, C)) if True else None
            if R in targets:
                found.append((a, b, cc))
print("small relations among the three starts (mod <T>):", found[:20])
