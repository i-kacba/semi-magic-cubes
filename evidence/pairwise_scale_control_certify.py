"""Certify all 24 gap classes of lambda * (additive grid) as differences of positive rational cubes.

For each gap D = lambda*g = c*k^3 (c cube-free), find a point on Y^2 = X^3 - 432 c^2 with PARI
ellrank, map it to x^3 + y^3 = c by x = (36c + Y)/(6X), y = (36c - Y)/(6X), and take a small
multiple with x*y < 0.  Output: D -> (u, w) with w^3 - u^3 = D, u, w > 0.
"""
import sys, json
from fractions import Fraction as F
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from pairwise_scale_control_rootno import gaps, factor
from cypari2 import Pari
pari = Pari(); pari.allocatemem(6 * 10**8)

def cfk(n):
    c = 1; k = 1
    for p, e in factor(n).items():
        c *= p ** (e % 3); k *= p ** (e // 3)
    return c, k

def frac(z):
    return F(int(pari.numerator(z)), int(pari.denominator(z)))

def witness(c, effort=1):
    E = pari.ellinit([0, 0, 0, 0, -432 * c * c])
    r = pari.ellrank(E, effort)
    lo, hi, pts = int(r[0]), int(r[1]), r[3]
    best = None
    for P in pts:
        for n in range(1, 13):
            Q = pari.ellmul(E, P, n)
            if len(Q) < 2: continue
            X, Y = frac(Q[0]), frac(Q[1])
            for s in (1, -1):
                x = (36 * c + s * Y) / (6 * X); y = (36 * c - s * Y) / (6 * X)
                assert x**3 + y**3 == c
                if x > 0 > y:
                    w, u = x, -y
                    h = max(w.denominator, w.numerator)
                    if best is None or h < best[0]: best = (h, w, u)
    return lo, hi, best

if __name__ == "__main__":
    a1, a2, b1, b2, lam = map(int, sys.argv[1:6])
    G = sorted(set(gaps(b1, b2, a1, a2)))
    out = {}; ok = True
    for g in G:
        D = lam * g
        c, k = cfk(D)
        lo, hi, best = witness(c)
        if best is None:
            lo, hi, best = witness(c, 3)
        if best is None:
            print(g, D, "c", c, "rank", lo, hi, "NO WITNESS", flush=True); ok = False; continue
        _, w, u = best
        w, u = w * k, u * k
        assert w > 0 and u > 0 and w**3 - u**3 == D
        out[D] = (str(u), str(w))
        print(g, D, "c", c, "rank", lo, hi, "digits", len(str(w.denominator)), flush=True)
    print("ALL OK" if ok else "INCOMPLETE")
    json.dump(out, open(f'wit_{a1}_{a2}_{b1}_{b2}_{lam}.json', 'w'))
