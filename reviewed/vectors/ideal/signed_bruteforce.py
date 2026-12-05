"""Brute-force cross-check of signed_search.py for tiny N: group all rows (x,y,z) by key and list triples.
Counts grids (unordered triples of rows with a common key, no zero root, all nine roots in [-N,N]) by the number
of distinct roots.  Run: python3 -I signed_bruteforce.py N"""
import sys
from itertools import combinations
from collections import defaultdict, Counter
N = int(sys.argv[1]) if len(sys.argv) > 1 else 16
vals = [t for t in range(-N, N + 1) if t]
by = defaultdict(list)
for x in vals:
    for y in vals:
        if y == x: continue
        for z in vals:
            if z == y or z == x: continue
            by[(y**3 - x**3, z**3 - y**3)].append((x, y, z))
cnt = Counter(); ex = {}
for key, rows in by.items():
    if len(rows) < 3: continue
    for tr in combinations(rows, 3):
        k = len({c for r in tr for c in r})
        cnt[k] += 1
        ex.setdefault(k, tr)
print("N", N, "grids by number of distinct roots:", dict(sorted(cnt.items())))
for k in sorted(ex, reverse=True)[:3]: print(" example with", k, "distinct roots:", ex[k])
