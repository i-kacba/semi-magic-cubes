#!/usr/bin/env python3
"""S_6-guided scan: eight-cube grids whose magic sum is a cube.

The ten tropes of a grid are the magic sum S and the nine cells.  A transposition of one P with
one Q exchanges S with one cell and maps cubes to (signed) cubes.  Hence

   positive grid with eight cube cells AND cube magic sum   <=>   signed grid with nine cube cells,

and the positive nine-cube problem is the statement "nine of the ten tropes are cubes" with a
prescribed sign pattern.  This script builds every eight-cube grid obtainable from the six-cube
seeds (two full columns) by adding a third column with two cubes, and tests the tenth trope.

It also verifies the transposition formula of the trope coordinates on each grid.

Input (read-only): seeds file with lines "p q" (row gaps), default path below.
Run:  nice -n 19 python3 -B s6_scan.py [seeds] [max_seeds]
"""
import math
import sys
from pathlib import Path

DEFAULT = Path(__file__).resolve().parents[3] / "evidence/seeds-20000.txt"
path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT
LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
B = 20000
CUBE = {n**3: n for n in range(1, 4 * B)}
X3 = [x**3 for x in range(1, B + 1)]


def icbrt(n):
    if n < 0:
        r = icbrt(-n)
        return None if r is None else -r
    r = round(n ** (1 / 3))
    for c in (r - 1, r, r + 1):
        if c >= 0 and c**3 == n:
            return c
    return None


def reps(Dv):
    """all positive (x, y) with y^3 - x^3 = Dv"""
    out = []
    h = 1
    while h**3 < Dv:
        if Dv % h == 0:
            t = 4 * (Dv // h) - h * h
            if t > 0 and t % 3 == 0:
                s = math.isqrt(t // 3)
                if s * s == t // 3 and (s - h) % 2 == 0 and s > h:
                    out.append(((s - h) // 2, (s + h) // 2))
        h += 1
    return out


def tropes(P, Q):
    S = sum(P) - sum(Q)
    return S, [[P[i] - Q[j] for j in range(3)] for i in range(3)]


def transpose_check(P, Q):
    """y-coordinates, swap y_{P_0} <-> y_{Q_0}, and compare with the predicted signed permutation."""
    from fractions import Fraction as Fr
    sp, sq = sum(P), sum(Q)
    yP = [Fr(3 * x - (2 * sp - sq), 3) for x in P]
    yQ = [Fr(3 * x + (sp - 2 * sq), 3) for x in Q]
    S, M = tropes(P, Q)
    yP2, yQ2 = yP[:], yQ[:]
    yP2[0], yQ2[0] = yQ[0], yP[0]
    S2 = -sum(yP2)
    M2 = [[S2 + yP2[i] - yQ2[j] for j in range(3)] for i in range(3)]
    ok = (S2 == M[0][0]) and (M2[0][0] == S)
    ok &= all(M2[0][j] == M[0][j] for j in (1, 2)) and all(M2[i][0] == M[i][0] for i in (1, 2))
    ok &= sorted(M2[i][j] for i in (1, 2) for j in (1, 2)) == sorted(-M[i][j] for i in (1, 2) for j in (1, 2))
    return ok


def main():
    seeds = grids = cube_sum = full = 0
    transposition_ok = True
    seen = set()
    hits = []
    for line in open(path):
        if seeds >= LIMIT:
            break
        p, q = map(int, line.split())
        chains = []
        for x3 in X3:
            y = CUBE.get(x3 + p)
            if y is None:
                continue
            z = CUBE.get(x3 + q)
            if z is None:
                continue
            chains.append(x3)
        if len(chains) != 2:
            continue
        seeds += 1
        thirds = []
        for (x, y) in reps(p):
            thirds.append(x**3)                     # rows 0,1 cubes
        for (x, z) in reps(q):
            thirds.append(x**3)                     # rows 0,2 cubes
        for (y, z) in reps(q - p):
            thirds.append(y**3 - p)                 # rows 1,2 cubes
        for v0 in set(thirds):
            if v0 in chains or v0 <= 0:
                continue
            cells = [v0, v0 + p, v0 + q]
            ncube = sum(1 for v in cells if icbrt(v) is not None)
            if ncube == 3:
                full += 1
                hits.append(("FULL POSITIVE GRID", p, q, chains, v0))
                continue
            if ncube != 2:
                continue
            P = [0, p, q]
            Q = [-chains[0], -chains[1], -v0]
            key = tuple(sorted(P[i] - Q[j] for i in range(3) for j in range(3)))
            if key in seen:
                continue
            seen.add(key)
            grids += 1
            S, M = tropes(P, Q)
            if grids <= 200:
                transposition_ok &= transpose_check(P, Q)
            if icbrt(S) is not None:
                cube_sum += 1
                hits.append(("EIGHT CUBES + CUBE SUM", p, q, chains, v0, S))
    print("seeds with exactly two chains:", seeds)
    print("distinct positive eight-cube grids built:", grids)
    print("transposition formula verified on the first 200:", transposition_ok)
    print("grids with all nine cells cubes:", full)
    print("eight-cube grids whose magic sum is a cube (= signed nine-cube grids):", cube_sum)
    for h in hits:
        print("HIT", h)


if __name__ == "__main__":
    main()
