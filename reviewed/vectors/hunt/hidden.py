#!/usr/bin/env python3
"""Is there a hidden universal reason why the ninth cell of an eight-cube grid is never a cube?

For every eight-cube grid built from the seed file (same construction as ../wildcard/s6_scan.py) and every
prime p = 1 mod 3 dividing one of the eight known roots, the ninth value m is congruent mod p to a quantity
built from the known cubes:
  p | root in the row of the hole     -> m = column gap           (mod p)
  p | root in the column of the hole  -> m = row gap              (mod p)
  p | root of the opposite 2x2 block  -> m = sum of two known cubes (mod p)
If m were a cube, each of these would have to be a cubic residue mod p.  Under independence a condition holds
with probability 1/3.  We compare the number of grids passing all conditions with the expected number, and
tabulate the pass rate per condition type.  A pass rate far from 1/3, or no survivors where several are
expected, would point to a hidden law.

Run: nice -n 19 python3 -I hidden.py
"""
import math, sys
from collections import Counter
from pathlib import Path
SEEDS = Path(__file__).resolve().parents[3] / "evidence/seeds-20000.txt"
B = 20000
CUBE = {n**3: n for n in range(1, 4*B)}
X3 = [x**3 for x in range(1, B+1)]

def icbrt(n):
    if n <= 0: return None
    r = round(n ** (1/3))
    for c in (r-1, r, r+1):
        if c > 0 and c**3 == n: return c
    return None

def reps(Dv):
    out = []; h = 1
    while h**3 < Dv:
        if Dv % h == 0:
            t = 4*(Dv//h) - h*h
            if t > 0 and t % 3 == 0:
                s = math.isqrt(t//3)
                if s*s == t//3 and (s-h) % 2 == 0 and s > h: out.append(((s-h)//2, (s+h)//2))
        h += 1
    return out

def prime_factors(n):
    out = set(); d = 2
    while d*d <= n:
        if n % d == 0:
            out.add(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.add(n)
    return out

def is_cubic_residue(a, p):
    a %= p
    return a == 0 or pow(a, (p-1)//3, p) == 1

grids = []; seen = set()
for line in open(SEEDS):
    p, q = map(int, line.split())
    chains = [x3 for x3 in X3 if (x3+p) in CUBE and (x3+q) in CUBE]
    if len(chains) != 2: continue
    thirds = [x**3 for (x, y) in reps(p)] + [x**3 for (x, z) in reps(q)] + [y**3 - p for (y, z) in reps(q-p)]
    for v0 in set(thirds):
        if v0 in chains or v0 <= 0: continue
        cells = [v0, v0+p, v0+q]
        cub = [icbrt(v) for v in cells]
        if sum(c is not None for c in cub) != 2: continue
        P = [0, p, q]; Q = [-chains[0], -chains[1], -v0]
        key = tuple(sorted(P[i]-Q[j] for i in range(3) for j in range(3)))
        if key in seen: continue
        seen.add(key); grids.append((P, Q))

from math import gcd
from functools import reduce
prim = {}
for P, Q in grids:
    M = [[P[i]-Q[j] for j in range(3)] for i in range(3)]
    R = [[icbrt(M[i][j]) for j in range(3)] for i in range(3)]
    g = reduce(gcd, [r for row in R for r in row if r is not None])
    # the hole value must also be divisible by g^3 for a scaled copy; reduce only if it is
    hole = [(i, j) for i in range(3) for j in range(3) if R[i][j] is None][0]
    if M[hole[0]][hole[1]] % g**3 != 0: g = 1
    Pp = [x // g**3 if x % g**3 == 0 else None for x in P]; Qp = [x // g**3 if x % g**3 == 0 else None for x in Q]
    if None in Pp or None in Qp: Pp, Qp = P, Q
    key = tuple(sorted(Pp[i]-Qp[j] for i in range(3) for j in range(3)))
    prim[key] = (Pp, Qp)
grids = list(prim.values())

stat = Counter(); passes_all = 0; expected = 0.0; nconds = Counter(); survivors = []; byp = Counter()
for P, Q in grids:
    M = [[P[i]-Q[j] for j in range(3)] for i in range(3)]
    R = [[icbrt(M[i][j]) for j in range(3)] for i in range(3)]
    hole = [(i, j) for i in range(3) for j in range(3) if R[i][j] is None]
    hi, hj = hole[0]; m = M[hi][hj]
    conds = []
    for i in range(3):
        for j in range(3):
            if (i, j) == (hi, hj): continue
            if i == hi:   kind, target = 'row-arm', Q[j] - Q[hj]
            elif j == hj: kind, target = 'col-arm', P[hi] - P[i]
            else:         kind, target = 'block',   M[hi][j] + M[i][hj]
            for pr in prime_factors(R[i][j]):
                if pr % 3 != 1 or target % pr == 0: continue
                conds.append((kind, pr, is_cubic_residue(target, pr)))
    conds = list({(k, p): ok for k, p, ok in conds}.items())
    for (kind, pr), ok in conds:
        stat[(kind, ok)] += 1; byp[(pr <= 100, ok)] += 1
    nconds[len(conds)] += 1
    expected += 3.0 ** (-len(conds))
    if all(ok for _, ok in conds):
        passes_all += 1; survivors.append((P, Q, m, len(conds)))

print("primitive eight-cube grids:", len(grids))
for kind in ('row-arm', 'col-arm', 'block'):
    a, b = stat[(kind, True)], stat[(kind, False)]
    print(f"  {kind:8s}: conditions {a+b:5d}, pass {a:5d}  rate {a/max(a+b,1):.4f}  (1/3 = 0.3333)")
for small in (True, False):
    a, b = byp[(small, True)], byp[(small, False)]
    print(f"  primes {'<= 100' if small else '>  100'}: conditions {a+b:5d}, pass rate {a/max(a+b,1):.4f}")
print("number of conditions per grid:", dict(sorted(nconds.items())))
print(f"grids passing all conditions: {passes_all}   expected under independence at rate 1/3: {expected:.2f}")
for P, Q, m, k in sorted(survivors, key=lambda t: -t[3])[:8]:
    print("  survivor with", k, "conditions: P", P, "Q", Q, " ninth value", m)
