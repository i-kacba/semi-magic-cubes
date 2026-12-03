"""Row cubic group law experiments for the whole-square blackboard.

E_row(p,q): q*y^3 - p*z^3 - (q-p)*x^3 = 0 with base point O = (1:1:1).
A start (x,y,z) with y^3-x^3 = p*w^3, z^3-x^3 = q*w^3 is a point of E_row;
its scale class is f(P) = (y^3-x^3)/(p*x^3) modulo rational cubes.
"""
from fractions import Fraction as Fr
from math import gcd
import sys


def cubic(p, q):
    def F(P):
        x, y, z = P
        return q * y**3 - p * z**3 - (q - p) * x**3

    def grad(P):
        x, y, z = P
        return (-3 * (q - p) * x**2, 3 * q * y**2, -3 * p * z**2)

    return F, grad


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def norm(P):
    xs = [Fr(c) for c in P]
    den = 1
    for c in xs:
        den = den * c.denominator // gcd(den, c.denominator)
    ints = [int(c * den) for c in xs]
    g = 0
    for c in ints:
        g = gcd(g, c)
    ints = [c // g for c in ints]
    for c in ints:
        if c != 0:
            if c < 0:
                ints = [-d for d in ints]
            break
    return tuple(ints)


def third(F, grad, P, Q):
    """Third intersection of the line PQ (or the tangent if P == Q)."""
    P, Q = norm(P), norm(Q)
    if P != Q:
        B = dot(grad(P), Q)
        C = dot(grad(Q), P)
        R = tuple(C * a - B * b for a, b in zip(P, Q))
        return norm(R)
    g = grad(P)
    # pick a second point on the tangent line g . X = 0
    cands = [(g[1], -g[0], 0), (g[2], 0, -g[0]), (0, g[2], -g[1])]
    for Q2 in cands:
        if any(Q2) and norm(Q2) != P:
            break
    C = dot(grad(Q2), P)
    D = F(Q2)
    R = tuple(D * a - C * b for a, b in zip(P, Q2))
    return norm(R)


class Group:
    def __init__(self, p, q):
        self.F, self.grad = cubic(p, q)
        self.O = (1, 1, 1)
        self.Op = third(self.F, self.grad, self.O, self.O)  # tangent point at O

    def neg(self, P):
        return third(self.F, self.grad, P, self.Op)

    def add(self, P, Q):
        R = third(self.F, self.grad, P, Q)
        return third(self.F, self.grad, R, self.O)


def cube_free_class(n):
    """Cube-free representative of a nonzero rational modulo cubes."""
    n = Fr(n)
    num, den = n.numerator, n.denominator
    sign = -1 if num < 0 else 1
    num = abs(num)
    # n ~ num * den^2 modulo cubes
    m = num * den * den
    from sympy import factorint
    out = 1
    for pr, e in factorint(m).items():
        out *= pr ** (e % 3)
    return sign * out


def f_class(p, P):
    x, y, z = P
    return cube_free_class(Fr(y**3 - x**3, p * x**3))


if __name__ == "__main__":
    p, q = 1147, 65624
    G = Group(p, q)
    A = (24, 55, 206)
    B = (115, 178, 619)
    for P in (A, B):
        assert G.F(P) == 0, P
    print("O' (tangent point at O):", G.Op)
    print("-A =", G.neg(A), " -B =", G.neg(B))
    print("A+B =", G.add(A, B), " A-B =", G.add(A, G.neg(B)))
    print("class f(A) =", f_class(p, A), " class f(B) =", f_class(p, B))
    for P in (G.neg(A), G.neg(B), G.add(A, B), G.add(A, G.neg(B))):
        if all(c != 0 for c in P):
            print(P, "class", f_class(p, P))
