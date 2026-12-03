"""Impose the remaining Klein equation on three nontrivial taxicab pairs."""
from collections import defaultdict, Counter
from itertools import product
from pathlib import Path
import sys

from verify import inverse, lam, lines, verify_edges, primitive


def run(path):
    head, *rows = Path(path).read_text().splitlines()
    neighbors = defaultdict(set)
    alternatives = {}
    counts = Counter(dict.fromkeys(("triangles", "orientations", "Klein matches",
                                    "distinct cube grids"), 0))
    for row in rows:
        total, *xs = map(int, row.split())
        pairs = [(a, b) for a, b in zip(xs[::2], xs[1::2])]
        assert all(a <= b and a**3+b**3 == total for a, b in pairs)
        for a, b in pairs:
            if a == b:
                continue
            neighbors[a].add(b)
            alternatives[a, b] = {oriented for c, d in pairs if (c, d) != (a, b)
                                  for oriented in ((c, d), (d, c))}
    print(head, "multiple representation sums", len(rows), "graph edges", len(alternatives))
    for a, bs in neighbors.items():
        for b in sorted(bs):
            for c in sorted(bs.intersection(neighbors.get(b, ()))):
                assert a < b < c
                counts["triangles"] += 1
                e = (a, b, c)
                for data in product(alternatives[b, c], alternatives[a, c], alternatives[a, b]):
                    counts["orientations"] += 1
                    x, y = zip(*data)
                    A, B = (tuple(k**3 for k in row) for row in (x, y))
                    if sum(k**3*(u-v) for k, u, v in zip(e, A, B)) != 0:
                        continue
                    counts["Klein matches"] += 1
                    R = ((b*c, a*c, a*b), tuple(k*u for k, u in zip(e, x)),
                         tuple(k*u for k, u in zip(e, y)))
                    assert lam(A) == lam(B)
                    assert tuple(tuple(k**3 for k in row) for row in R) == inverse(A, B)
                    assert verify_edges(lines(R)) == R
                    if len({k for row in R for k in row}) == 9:
                        counts["distinct cube grids"] += 1
                        print("primitive roots", primitive(R))
    print(dict(counts))


if __name__ == "__main__":
    run(sys.argv[1])
