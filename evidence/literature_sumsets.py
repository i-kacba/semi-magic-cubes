"""Independent brute-force check of the signed search in literature_sumsets.cpp.

For signed nonzero roots |n| <= R, list every pair of bounded rows t, t+p, t+q of
nonzero cubes sharing a gap pair (p, q), then recount ALL integer rows of each pair
by brute force over |x| <= isqrt(p) + 1, which contains every solution of y^3 - x^3 = p:
same-sign roots give p >= x^2, opposite signs give p >= |x|^3.
Run: python3 -B literature_sumsets.py 150
"""

from itertools import combinations
from math import isqrt
import sys


def signed_cube_root(v):
    if v == 0:
        return None
    a = abs(v)
    r = round(a ** (1 / 3))
    while r**3 > a:
        r -= 1
    while (r + 1) ** 3 <= a:
        r += 1
    if r**3 != a:
        return None
    return r if v > 0 else -r


def seeds(bound):
    """Every (p, q, t1, t2): two bounded rows t1 < t2 sharing both gaps p < q."""
    cubes = [n**3 for n in range(-bound, bound + 1) if n]
    gaps = {t: {u - t for u in cubes if u > t} for t in cubes}
    found = []
    for t1, t2 in combinations(sorted(cubes), 2):
        for p, q in combinations(sorted(gaps[t1] & gaps[t2]), 2):
            found.append((p, q, t1, t2))
    return found


def global_rows(p, q):
    found = []
    for x in range(-isqrt(p) - 1, isqrt(p) + 2):
        t = x**3
        if x and signed_cube_root(t + p) is not None and signed_cube_root(t + q) is not None:
            found.append(t)
    return found


def main(bound):
    found = seeds(bound)
    reflected = sum(t1 + t2 in (-p, -q, -p - q) for p, q, t1, t2 in found)
    most = 0
    for p, q, t1, t2 in found:
        rows = global_rows(p, q)
        assert t1 in rows and t2 in rows
        most = max(most, len(rows))
        for three in combinations(rows, 3):
            if len({t + s for t in three for s in (0, p, q)}) == 9:
                print(f"SIGNED_WITNESS p={p} q={q} rows={three}")
    print(f"R={bound} two_row_seeds={len(found)} reflected_seeds={reflected} "
          f"max_global_rows={most}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 150)
