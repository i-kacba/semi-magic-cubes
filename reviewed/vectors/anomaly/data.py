"""Reproduce the seed population and export marked-point coordinates."""
import contextlib
import csv
import itertools
import json
import math
import runpy
from pathlib import Path


def grid(P, Q):
    M = [[p - q for q in Q] for p in P]
    roots = []
    for row in M:
        found = []
        for v in row:
            r = round(v ** (1 / 3))
            found.append(r if r ** 3 == v else None)
        roots.append(found)
    holes = [(i, j) for i in range(3) for j in range(3) if roots[i][j] is None]
    assert len(holes) == 1
    i, j = holes[0]
    m = M[i][j]
    S = sum(P) - sum(Q)

    def e2(v):
        return sum(a * b for a, b in itertools.combinations(v, 2))

    D = (e2(P) - e2(Q)) ** 2 - 4 * S * (math.prod(P) - math.prod(Q))
    assert D
    Z = {}
    R = {}
    lines = []
    for a, b in itertools.product(range(3), repeat=2):
        arms = [(a, l) for l in range(3) if l != b] + [(k, b) for k in range(3) if k != a]
        if (i, j) in arms:
            continue
        L = math.prod(M[k][l] for k, l in arms[:2]) + math.prod(M[k][l] for k, l in arms[2:]) - S * M[a][b]
        u = math.prod(roots[k][l] for k, l in arms)
        assert L * L == D + 4 * u ** 3
        Z[f'{a}{b}'] = (4 * u, 4 * L)
    for pi in itertools.permutations(range(3)):
        lines.append(math.prod(M[k][pi[k]] for k in range(3)))
        if pi[i] != j:
            continue
        a, b, c = [roots[k][pi[l]] * roots[l][pi[k]] for k, l in itertools.combinations(range(3), 2)]
        h = (a + b + c) ** 2 - (a*b + b*c + c*a)
        n = (a + b + c) * h - a*b*c
        assert D == 4*h**3 - 3*n*n
        R[''.join(map(str, pi))] = (12*h, -36*n)
    assert len(Z) == 5 and len(R) == 2
    return dict(P=P, Q=Q, M=M, roots=roots, hole=[i, j], m=m, S=S, D=D, Z=Z, R=R,
                lines=lines, gaps=[abs(a-b) for v in (P, Q) for a, b in itertools.combinations(v, 2)],
                distinct=len(set(sum(M, []))))


def main():
    with open('original.txt', 'w') as stream, contextlib.redirect_stdout(stream):
        result = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'hunt/hidden.py'))
    assert len(result['seen']) == 1196
    grids = [grid(P, Q) for P, Q in result['grids']]
    assert len(grids) == 227
    for i, g in enumerate(grids, 1):
        g['id'] = i
    with open('grids.json', 'w') as stream:
        json.dump(grids, stream, indent=1)
    with open('grid_summary.csv', 'w') as stream:
        out = csv.writer(stream)
        out.writerow(['id', 'm', 'S', 'D', 'hole_row', 'hole_col', 'distinct_values'])
        for g in grids:
            out.writerow([g['id'], g['m'], g['S'], g['D'], *g['hole'], g['distinct']])


if __name__ == '__main__':
    main()
