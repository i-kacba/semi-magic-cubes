#!/usr/bin/env python3
"""Sanity test of the twist-invariant height formula on Mordell curves.

For P = (a/e^2, .) on E_k : y^2 = x^3 + k (k a nonzero integer, gcd(a, e) = 1):

    hhat(P) = (1/6) * log( max(|a|^3, e^6 |k|) / gcd(a^3, k) ) + O(1),

with an absolute O(1): E_k is isomorphic over Qbar to E_1 by x = k^(1/3) x', the canonical height
is invariant, and on the fixed curve E_1 the canonical height differs from h(x')/2 by a bounded
amount; finally h(x') = h(x^3/k)/3.

The script estimates hhat by repeated doubling with exact rationals,
    hhat(P) ~ h(x(2^n P)) / (2 * 4^n),
and prints the difference to the formula for integral points on curves with very different k
(including highly non-minimal and highly divisible k, where the naive height h(x)/2 is far off).

Standard library only.  Run:  nice -n 19 python3 -B height_formula.py
"""
import math
import random
from fractions import Fraction as Fr


def dbl_x(x, k):
    # x(2P) = (x^4 - 8 k x) / (4 (x^3 + k))
    return (x**4 - 8 * k * x) / (4 * (x**3 + k))


def h(q):
    return math.log(max(abs(q.numerator), abs(q.denominator)))


def hhat(x, k, n=6):
    q = Fr(x)
    for _ in range(n):
        q = dbl_x(q, k)
    return h(q) / (2 * 4**n)


def formula(x, k):
    q = Fr(x)
    a = q.numerator
    e2 = q.denominator                       # = e^2
    return math.log(max(abs(a)**3, e2**3 * abs(k)) / math.gcd(a**3, k)) / 6


def main():
    rnd = random.Random(3)
    worst = 0.0
    rows = []
    for trial in range(60):
        kind = trial % 4
        if kind == 0:                        # generic integral point
            x = rnd.randint(2, 10**6)
            y = rnd.randint(2, 10**9)
        elif kind == 1:                      # point with x^3 and k sharing a large factor
            g = rnd.randint(2, 10**4)
            x = g * rnd.randint(1, 10**3)
            y = g * rnd.randint(1, 10**6)
        elif kind == 2:                      # grid-like size: x ~ k^(1/3)
            x = rnd.randint(10**5, 10**6)
            y = math.isqrt(x**3) + rnd.randint(10**7, 10**8)
        else:                                # non-minimal twist: scale by sixth powers
            t = rnd.randint(2, 50)
            x0, y0 = rnd.randint(2, 10**4), rnd.randint(2, 10**6)
            x, y = x0 * t * t, y0 * t**3
        k = y * y - x**3
        if k == 0:
            continue
        d = hhat(x, k) - formula(x, k)
        worst = max(worst, abs(d))
        rows.append((kind, d, 0.5 * math.log(abs(x)) - hhat(x, k)))
    for kind in range(4):
        ds = [r[1] for r in rows if r[0] == kind]
        nv = [r[2] for r in rows if r[0] == kind]
        print(f"kind {kind}: hhat - formula in [{min(ds):+.3f}, {max(ds):+.3f}];   "
              f"naive h(x)/2 - hhat in [{min(nv):+.2f}, {max(nv):+.2f}]")
    print(f"largest |hhat - formula| over {len(rows)} points: {worst:.3f}")


if __name__ == "__main__":
    main()
