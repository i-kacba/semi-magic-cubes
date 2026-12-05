"""Check of the elementary step in ../etale/REPORT.md section 8.4.

For a positive additive grid M_ij = P_i - Q_j (cells need not be cubes) the six transversal products
V_pi = prod_i M_{i,pi(i)} label the six line shapes (unordered triples of cubed pair products have product
prod(M)/V_pi).  Claims: with at least four distinct cell values,
  (a) if some axis has three distinct values there are at least three distinct V_pi;
  (b) if both axes are binary (two equal values each) the six triples contain both an isosceles and a scalene one.
Exhaustive over small integer grids.  Run: nice -n 19 python3 -I shape_count.py
"""
from itertools import permutations, product
from fractions import Fraction
PERMS = list(permutations(range(3)))

def triples(M):
    out = []
    for pi in PERMS:
        # the other two transversals of the same parity, columns = opposite-parity transversals
        same = [s for s in PERMS if s != pi and all(s[i] != pi[i] for i in range(3))]
        opp = [s for s in PERMS if sum(s[i] == pi[i] for i in range(3)) == 1]
        tr = []
        for col in opp:
            cells = [(i, col[i]) for i in range(3) if col[i] != pi[i]]
            tr.append(M[cells[0][0]][cells[0][1]] * M[cells[1][0]][cells[1][1]])
        out.append(tuple(sorted(tr)))
    return out

bad_a = bad_b = tested_a = tested_b = 0
R = 7
for x1, x2, y1, y2, m in product(range(0, R), range(0, R), range(0, R), range(0, R), range(1, R)):
    xs = (0, x1, x2); ys = (0, y1, y2)
    M = [[m + xs[i] + ys[j] for j in range(3)] for i in range(3)]
    vals = {v for row in M for v in row}
    if len(vals) < 4: continue
    V = {M[0][p[0]] * M[1][p[1]] * M[2][p[2]] for p in PERMS}
    nx, ny = len(set(xs)), len(set(ys))
    T = triples(M)
    if nx == 3 or ny == 3:
        tested_a += 1
        if len(V) < 3: bad_a += 1
    elif nx == 2 and ny == 2:
        tested_b += 1
        iso = any(len(set(t)) < 3 for t in T); sca = any(len(set(t)) == 3 for t in T)
        if not (iso and sca): bad_b += 1
print('case (a): grids', tested_a, 'violations', bad_a)
print('case (b): grids', tested_b, 'violations', bad_b)
