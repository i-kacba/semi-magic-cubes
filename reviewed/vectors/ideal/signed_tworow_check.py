"""Validate the pair enumeration of signed_search.py: count two-row grids (pairs of rows with a common key,
six distinct nonzero roots in [-N,N]) by brute force and by the gap-table method.  Run: python3 -I signed_tworow_check.py N"""
import sys
from collections import defaultdict
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
vals = [t for t in range(-N, N + 1) if t]
by = defaultdict(list)
for x in vals:
    for y in vals:
        for z in vals:
            if len({x, y, z}) == 3: by[(y**3 - x**3, z**3 - y**3)].append((x, y, z))
brute = set()
for rows in by.values():
    for a in range(len(rows)):
        for b in range(a + 1, len(rows)):
            if len(set(rows[a] + rows[b])) == 6: brute.add(tuple(sorted((rows[a], rows[b]))))
gap = defaultdict(list)
for x in vals:
    for y in vals:
        if x != y: gap[y**3 - x**3].append((x, y))
table = set()
for g, R in gap.items():
    for i in range(len(R)):
        for k in range(i + 1, len(R)):
            (xi, yi), (xk, yk) = R[i], R[k]
            for zk, zi in gap.get(yi**3 - yk**3, []):
                r1, r2 = (xi, yi, zi), (xk, yk, zk)
                if len(set(r1 + r2)) == 6: table.add(tuple(sorted((r1, r2))))
print("N", N, "two-row grids: brute force", len(brute), "gap-table method", len(table), "equal sets:", brute == table)
