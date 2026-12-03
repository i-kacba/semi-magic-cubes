"""Reconstruct the archived sample and build controls with seven specified cubes."""
import csv
from itertools import combinations, product
from math import prod
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
source = runpy.run_path(str(here.parent / "kill/check.py"))
tags = {
    int(t.split(":")[0][1:]): [tuple(map(int, p)) for p in t.split(":")[1:]]
    for t, _ in (line.split(" ", 1) for line in
                 (here.parent / "gram/grid_pairs.out").read_text().splitlines())
}
assert len(tags) == 399 and set(range(1, 401)) - tags.keys() == {315}
with (here.parent / "lines/control_results.csv").open() as stream:
    source_lines = {
        (int(row["grid"]), tuple(map(int, row["permutation"]))):
        tuple(int(row[key]) for key in ("D", "a", "b", "c"))
        for row in csv.DictReader(stream)
    }

def e2(values):
    return sum(a * b for a, b in combinations(values, 2))

def inspect(P, Q):
    M = [[a - b for b in Q] for a in P]
    c = [[source["zcube"](v) for v in row] for row in M]
    S = sum(P) - sum(Q)
    D = (e2(P) - e2(Q)) ** 2 - 4 * S * (prod(P) - prod(Q))
    pts = {}
    assert D
    for i, j in product(range(3), repeat=2):
        arms = [(i, l) for l in range(3) if l != j] + [(k, j) for k in range(3) if k != i]
        if any(c[k][l] is None for k, l in arms):
            continue
        vals = [M[k][l] for k, l in arms]
        u = prod(c[k][l] for k, l in arms)
        L = vals[0] * vals[1] + vals[2] * vals[3] - S * M[i][j]
        assert L**2 - 4*u**3 == D
        pts[i, j] = [u, L]
    return D, M, pts

def pair_rows(P, Q, archived=False):
    D, M, pts = inspect(P, Q)
    pairs = []
    for (i,j), (k,l) in combinations(pts, 2):
        if i == k:
            T = M[i][3-j-l]
            gap = M[i][l] - M[i][j]
            r,s = [P[n] - P[i] for n in range(3) if n != i]
        elif j == l:
            T = M[3-i-k][j]
            gap = M[k][j] - M[i][j]
            r,s = [Q[j] - Q[n] for n in range(3) if n != j]
        else:
            continue
        if not T or not gap:
            continue
        A,B = M[i][j], M[k][l]
        G,F = T*gap, r*s-A*B
        u,L = pts[i,j]
        w,Lp = pts[k,l]
        assert (L-Lp,L+Lp) == (2*G,2*F)
        assert u**3-w**3 == F*G
        pairs.append([3*i+j+1, 3*k+l+1, u, L, w, Lp, F, T, gap])
    if archived:
        assert len(pairs) == 4 and len(pts) == 5
    return D, pairs, pts

grids = list(source["grids"](source["seeds"], 400))
assert len(grids) == 400
for number, (P,Q) in enumerate(grids, 1):
    if number not in tags:
        continue
    D,pairs,pts = pair_rows(P,Q,True)
    M = [[a-b for b in Q] for a in P]
    p,q = tags[number]
    assert set(pts) == {(i, j) for perm in (p, q) for i, j in enumerate(perm)}
    for perm in (p, q):
        triples = [source["zcube"](M[i][perm[j]] * M[j][perm[i]])
                   for i, j in ((1, 2), (0, 2), (0, 1))]
        assert (D, *triples) == source_lines[number, perm]
    print(f'grid({number},{D},{pairs});')

# Change the third column in the first two eight-cube grids. The two complete
# columns stay cubes and the selected cell in the new third column is a cube.
for g, row, root in [(1,0,1),(1,0,7),(1,0,64),(1,1,121),
                     (2,0,5),(2,0,27),(2,1,343),(2,1,206)]:
    P,Q = grids[g-1]
    Q = (*Q[:2], P[row]-root**3)
    assert min(P) > max(Q)
    D,pairs,_ = pair_rows(P,Q)
    assert any((item[0]-1)//3 == row == (item[1]-1)//3 for item in pairs)
    print(f'grid("{g}-{row}-{root}",{D},{pairs});')
