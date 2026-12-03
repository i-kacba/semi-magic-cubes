#!/usr/bin/env python3
"""The transversal discriminant is Zariski's nine-cuspidal sextic.

F(a,b,c) = lambda(a^3, b^3, c^3),  lambda(A,B,C) = A^2+B^2+C^2-2AB-2BC-2CA.

Checks (exact, over F_p with p = 1 mod 3 so that the cusps are rational):
  1. F = 0 has exactly nine singular points, at (0:1:z), (1:0:z), (1:z:0) with z^3 = 1,
     each with Hessian of rank 1 (a cusp, since the curve is locally x^2 = y^3).
  2. No conic passes through the nine points: the 9 x 6 evaluation matrix has rank 6,
     so the superabundance of conics through the cusps is 9 - 6 = 3.  By Zariski / Libgober
     the Alexander polynomial is (t^2 - t + 1)^3 and the 6-fold cyclic plane has irregularity 3,
     while the double and triple planes are regular.
  3. The four quasi-toric decompositions of Cogolludo-Agustin--Libgober, Example 6.1, are the
     three cell points and the transversal point of the grid:
        F = (a^3+b^3-c^3)^2 - 4 a^3 b^3   (and cyclic),      F = 4 H^3 - 3 N^2.

Standard library only.  Run:  nice -n 19 python3 -B zariski.py
"""
import itertools
import random
import sys


def F(a, b, c):
    A, B, C = a**3, b**3, c**3
    return A*A + B*B + C*C - 2*A*B - 2*B*C - 2*C*A


def grad(a, b, c, p):
    A, B, C = a**3, b**3, c**3
    return ((2*A - 2*B - 2*C) * 3*a*a % p, (2*B - 2*A - 2*C) * 3*b*b % p, (2*C - 2*A - 2*B) * 3*c*c % p)


def rank_mod(rows, p):
    rows = [r[:] for r in rows]
    rk = 0
    for col in range(len(rows[0])):
        piv = next((r for r in range(rk, len(rows)) if rows[r][col] % p), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], -1, p)
        rows[rk] = [x * inv % p for x in rows[rk]]
        for r in range(len(rows)):
            if r != rk and rows[r][col] % p:
                f = rows[r][col]
                rows[r] = [(x - f * y) % p for x, y in zip(rows[r], rows[rk])]
        rk += 1
    return rk


def hessian_rank(pt, p):
    # second partials by exact polynomial differentiation of F in (a,b,c)
    a, b, c = pt
    A, B, C = a**3, b**3, c**3
    # F_a = 6 a^2 (A - B - C), etc.
    Faa = 12*a*(A - B - C) + 6*a*a*3*a*a
    Fbb = 12*b*(B - A - C) + 6*b*b*3*b*b
    Fcc = 12*c*(C - A - B) + 6*c*c*3*c*c
    Fab = 6*a*a*(-3*b*b)
    Fac = 6*a*a*(-3*c*c)
    Fbc = 6*b*b*(-3*c*c)
    Hm = [[Faa % p, Fab % p, Fac % p], [Fab % p, Fbb % p, Fbc % p], [Fac % p, Fbc % p, Fcc % p]]
    return rank_mod(Hm, p)


def main():
    ok = True
    for p in (7, 13, 19, 31):
        pts = []
        for a, b, c in itertools.product(range(p), repeat=3):
            if (a, b, c) == (0, 0, 0):
                continue
            # normalised projective representative
            first = next(v for v in (a, b, c) if v)
            if first != 1:
                continue
            if F(a, b, c) % p == 0 and grad(a, b, c, p) == (0, 0, 0):
                pts.append((a, b, c))
        w = [z for z in range(1, p) if pow(z, 3, p) == 1]
        expected = {(0, 1, z) for z in w} | {(1, 0, z) for z in w} | {(1, z, 0) for z in w}
        ranks = {hessian_rank(pt, p) for pt in pts}
        mat = [[x*x, y*y, z*z, x*y, x*z, y*z] for (x, y, z) in pts]
        rk = rank_mod([[v % p for v in row] for row in mat], p)
        print(f"p={p}: singular points {len(pts)}; equal to the nine expected cusps: {set(pts) == expected}; "
              f"Hessian ranks {sorted(ranks)}; rank of conic conditions {rk}; superabundance {len(pts) - rk}")
        ok &= (set(pts) == expected) and ranks == {1} and rk == 6

    rnd = random.Random(7)
    for _ in range(200):
        a, b, c = (rnd.randint(-10**6, 10**6) for _ in range(3))
        A, B, C = a**3, b**3, c**3
        s1, s2, s3 = a + b + c, a*b + b*c + c*a, a*b*c
        H, N = s1*s1 - s2, s1**3 - s1*s2 - s3
        v = F(a, b, c)
        ok &= v == (A + B - C)**2 - 4*A*B == (B + C - A)**2 - 4*B*C == (C + A - B)**2 - 4*C*A == 4*H**3 - 3*N*N
        ok &= N == a**3 + b**3 + c**3 + 2*(a*a*b + a*b*b + a*a*c + a*c*c + b*b*c + b*c*c + a*b*c)
    print("quasi-toric identities (three cell points, one transversal point) on 200 random integer triples:", ok)
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
