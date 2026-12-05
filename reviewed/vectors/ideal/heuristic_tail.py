"""Heuristic size of the event "a square of nine positive distinct cubes exists", from the eight-cube census.

Loads the primitive eight-cube grids exactly as ../hunt/hidden.py does (two full rows with roots <= 20000 from
the orchestrator's seed file), and treats the ninth cell m as a random integer of its size: P(m is a cube) =
(1/3) |m|^(-2/3).  Prints the expected number of nine-cube grids among the near-misses and the distribution
of their sizes.  A heuristic, not a proof.  Run: nice -n 19 python3 -I heuristic_tail.py
"""
import math
from pathlib import Path
HIDDEN = Path(__file__).resolve().parent.parent / 'hunt' / 'hidden.py'
src = HIDDEN.read_text()
head = src.split("stat = Counter()")[0]            # construction of `grids` only
ns = {'__file__': str(HIDDEN)}
exec(compile(head, 'hidden_head', 'exec'), ns)
grids, icbrt = ns['grids'], ns['icbrt']
exp = 0.0; sizes = []; pos = 0
for P, Q in grids:
    M = [[P[i]-Q[j] for j in range(3)] for i in range(3)]
    R = [[icbrt(M[i][j]) for j in range(3)] for i in range(3)]
    hole = [(i, j) for i in range(3) for j in range(3) if R[i][j] is None]
    if len(hole) != 1: continue
    m = M[hole[0][0]][hole[0][1]]
    Z = max(r for row in R for r in row if r is not None)
    sizes.append(Z)
    if m > 0:
        pos += 1
        exp += abs(m) ** (-2.0/3) / 3
sizes.sort()
print("primitive eight-cube grids:", len(sizes), "| with positive ninth cell:", pos)
print("expected number of nine-cube grids among them (heuristic):", "%.3e" % exp)
for lo, hi in [(1, 100), (100, 1000), (1000, 10000), (10000, 10**6)]:
    print("  largest known root in [%d, %d): %d grids" % (lo, hi, sum(lo <= z < hi for z in sizes)))
dec = [sum(10**k <= z < 10**(k+1) for z in sizes) for k in range(2, 5)]
a = sum(dec) / len(dec) / math.log(10) if dec else 0
print("grids per unit of log Z (average over three decades):", "%.1f" % a)
for Z0 in (2e4, 1e6):
    print("  tail beyond Z0 = %.0e under 'a per unit log Z, P = 1/(3 Z^2)':  %.1e" % (Z0, a / (6 * Z0 * Z0)))
