"""PARI search and checks for NineQuotientControl.lean (needs cypari2, PARI/GP 2.19).

Face curve of vertical gap m and horizontal gap n: Y^2 = X^3 + (3 n X + 4 n m^2)^2.

    python -B nine_quotient_control_search.py controls     # supplied tables: points, ranks, 2P, reciprocals
    python -B nine_quotient_control_search.py filter 100   # AP-free shapes, all 18 root numbers -1
    python -B nine_quotient_control_search.py points 5 53 34 47   # explicit X > 0 points, 18 curves
    python -B nine_quotient_control_search.py marked 5 53 34 47 800  # s with X + V^2 = (V s)^2
"""
import itertools
import sys
from fractions import Fraction as F
from math import gcd, isqrt

import cypari2
import numpy as np

pari = cypari2.Pari()
pari.allocatemem(10 ** 9)


def curve(m, n):
    c = 4 * n * m * m
    return pari.ellinit([0, 9 * n * n, 0, 6 * n * c, c * c])


def short(m, n):
    return 24 * n * n * m * m - 27 * n ** 4, 54 * n ** 6 - 72 * n ** 4 * m * m + 16 * n * n * m ** 4


def cells(h1, h2, v1, v2):
    return [v + h for v in (0, v1, v1 + v2) for h in (0, h1, h1 + h2)]


def ap_free(vals):
    s = set(vals)
    return not any((x + z) % 2 == 0 and (x + z) // 2 in s for x, z in itertools.combinations(vals, 2))


def frac(x):
    return F(int(pari.numerator(x)), int(pari.denominator(x)))


def point(m, n):
    """A point with X > 0: small-height search, else multiples of ellrank generators."""
    E = curve(m, n)
    p = [q for q in pari.ellratpoints(E, 3000) if len(q) == 2 and q[0] > 0]
    if p:
        q = min(p, key=lambda q: len(str(q[0])))
        return frac(q[0]), frac(q[1])
    best, c = None, 4 * n * m * m
    for g in pari.ellrank(E)[3]:
        for k in range(1, 13):
            for t in (None, [0, c], [0, -c]):
                q = pari.ellmul(E, g, k)
                q = pari.elladd(E, q, t) if t else q
                if len(q) == 2 and q[0] > 0 and (best is None or len(str(q[0])) < len(str(best[0]))):
                    best = (frac(q[0]), frac(q[1]))
    return best


CONTROLS = {
    "kacperA": ((3, 228, 231), (60, 70, 130),
                [(120, 2360), (7980, 846640), (960, 346240), (1960, 115640), (11172, 4535832),
                 (2200, 253000), (6760, 615160), (14725, 7188175), (270400, 246942800)]),
    "kacperB": ((1, 13, 14), (45, 60, 105),
                [(675, 20250), (1404, 168480), (8100, 858600), (360, 16920), (3600, 392400),
                 (1800, 99000), (1260, 65520), (441000, 293397300), (1800, 77400)]),
}


def controls():
    for name, (H, V, pts) in CONTROLS.items():
        vals = cells(H[0], H[1], V[0], V[1])
        print(name, "cells", vals, "distinct", len(set(vals)) == 9, "AP-free", ap_free(vals))
        k = 0
        for v in V:
            for h in H:
                g = gcd(v, h)
                m, n = v // g, h // g
                X, Y = pts[k]
                k += 1
                ok = Y * Y == X ** 3 + (3 * n * X + 4 * n * m * m) ** 2
                A, B = short(m, n)
                x = X + 3 * n * n
                lam = F(3 * x * x + A, 2 * Y)
                x2 = lam * lam - 2 * x
                print(f"  face m/n={m}/{n} on_curve={ok} rank={list(pari.ellrank(curve(m, n))[:2])} "
                      f"x(2P)={x2}")
        for v in V:
            for h in H:
                g = gcd(v, h)
                n, m = v // g, h // g
                E = curve(m, n)
                print(f"  reciprocal m/n={m}/{n} rank={list(pari.ellrank(E)[:2])} "
                      f"rootno={pari.ellrootno(E)} torsion={pari.elltors(E)[0]}")


def filt(N):
    M = 2 * N
    w = np.zeros((M + 1, M + 1), dtype=np.int8)
    cache = {}
    for V in range(1, M + 1):
        for H in range(1, M + 1):
            g = gcd(V, H)
            key = (V // g, H // g)
            if key not in cache:
                E = curve(*key)
                cache[key] = 0 if len(E) == 0 else int(pari.ellrootno(E))
            w[V, H] = cache[key]
    both = (w == -1) & (w.T == -1)
    hits = []
    for h1 in range(1, N + 1):
        for h2 in range(1, N + 1):
            good = both[:, h1] & both[:, h2] & both[:, h1 + h2]
            idx = [int(i) for i in np.nonzero(good)[0] if 0 < i <= N]
            gs = set(np.nonzero(good)[0].tolist())
            for v1 in idx:
                for v2 in idx:
                    if v1 + v2 in gs:
                        vals = cells(h1, h2, v1, v2)
                        if len(set(vals)) == 9 and ap_free(vals):
                            hits.append((h1 + h2 + v1 + v2, (h1, h2, v1, v2)))
    hits.sort()
    print(f"N={N}: fraction of root number -1 {np.mean(w[1:, 1:] == -1):.3f}, both orientations "
          f"{np.mean(both[1:, 1:]):.3f}; AP-free nine-distinct shapes with all 18 root numbers -1: "
          f"{len(hits)}; smallest {hits[:4]}")


def points(h1, h2, v1, v2):
    Hs, Vs = (h1, h2, h1 + h2), (v1, v2, v1 + v2)
    for m, n in [(v, h) for v in Vs for h in Hs] + [(h, v) for v in Vs for h in Hs]:
        E = curve(m, n)
        P = point(m, n)
        print(f"  m={m} n={n} rank={list(pari.ellrank(E)[:2])} X={P[0]} Y={P[1]}")


def marked(h1, h2, v1, v2, bound):
    Hs, Vs = (h1, h2, h1 + h2), (v1, v2, v1 + v2)
    for m, n in [(v, h) for v in Vs for h in Hs] + [(h, v) for v in Vs for h in Hs]:
        found = []
        for q in range(1, bound + 1):
            for p in range(q + 1, bound + 1):
                if gcd(p, q) == 1:
                    rhs = m * m * (p * p - q * q) ** 3 + n * n * (3 * p * p + q * q) ** 2 * q * q
                    if isqrt(rhs) ** 2 == rhs:
                        found.append(f"{p}/{q}")
        print(f"  m={m} n={n} marked s (1 < |s|, height <= {bound}): {found[:4]}")


if __name__ == "__main__":
    cmd, a = sys.argv[1], [int(x) for x in sys.argv[2:]]
    {"controls": lambda: controls(), "filter": lambda: filt(a[0]),
     "points": lambda: points(*a), "marked": lambda: marked(*a)}[cmd]()
