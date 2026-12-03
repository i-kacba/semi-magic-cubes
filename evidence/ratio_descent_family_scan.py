"""Computational survey behind RatioDescentFamily.lean (external evidence, not a proof).

For coprime m, n the rectangle quotient is E(m, n): Y^2 = X^3 + (3nX + 4nm^2)^2, with
a = 3n, b = 4nm^2, kappa = 2b - 8n^3 = 8n(m^2 - n^2).  This script reports, using the exact
local-solvability Selmer computation of rectangle_quotient_rank.py (imported read-only):

  1. `grid`: all coprime m, n <= N: PARI ellrank bounds, dim Sel(alpha), dim Sel(alphahat),
     split primes of 3*kappa, and whether (m, n) lies in the 3-adic family v3(n) + 2 v3(m) = 2
     where RatioDescentFamily proves termination uniformly;
  2. `cube`: the family m = 3, n = k^3 (3 does not divide k), where (S1) holds for every k;
  3. `members`: the k <= K for which k(9 - k^6) has no prime factor = 1 (mod 3), i.e. the
     hypothesis of RatioDescentFamily.family_three_cube.

    /tmp/rqr-venv/bin/python -IB ratio_descent_family_scan.py grid 24
    /tmp/rqr-venv/bin/python -IB ratio_descent_family_scan.py cube 20
    /tmp/rqr-venv/bin/python -IB ratio_descent_family_scan.py members 400
"""

import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rectangle_quotient_rank as R  # noqa: E402


def v3(x):
    c = 0
    while x % 3 == 0:
        x //= 3
        c += 1
    return c


def row(gp, m, n, selmer=True):
    a, b = 3 * n, 4 * n * m * m
    kap = 8 * n * (m * m - n * n)
    split = [p for p in R.factor(3 * kap) if p % 3 == 1]
    rk = gp(f"ellrank(ellinit([0,{a * a},0,{2 * a * b},{b * b}]))")[:2]
    line = (f"{m}/{n} rank{list(rk)} split={split} 3adicFamily={v3(n) + 2 * v3(m) == 2} "
            f"rat={sorted(R.factor(2 * b))}")
    if selmer:
        out, _ = R.selmer(n, m, verbose=False)
        da = round(math.log(len(out['alpha'][2]), 3))
        dh = round(math.log(len(out['alphahat'][2]), 3))
        line += f" dSelA={da} dSelAh={dh}"
    return line


def main():
    mode, bound = sys.argv[1], int(sys.argv[2])
    if mode == "members":
        mem = [k for k in range(1, bound + 1) if k % 3 and
               all(p == 2 or p % 3 == 2 for p in R.factor(k * (9 - k ** 6)))]
        print(len(mem), mem)
        return
    from cypari2 import Pari
    gp = Pari()
    gp.allocatemem(8 * 10**8)
    if mode == "grid":
        for s in range(2, 2 * bound + 1):
            for m in range(1, s):
                n = s - m
                if n <= bound and m <= bound and m != n and math.gcd(m, n) == 1:
                    print(row(gp, m, n), flush=True)
    elif mode == "cube":
        for k in range(1, bound + 1):
            if k % 3:
                n = k ** 3
                kap = 8 * n * (9 - n * n)
                small = len([p for p in R.factor(3 * kap) if p % 3 == 1]) <= 1
                print(f"k={k} " + row(gp, 3, n, selmer=small), flush=True)


if __name__ == "__main__":
    main()
