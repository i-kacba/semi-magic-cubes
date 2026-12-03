"""Upper bounds for abelian cube covers of the fifteen collision hyperplanes."""

from collections import Counter
from itertools import combinations
from math import comb

PRIME = 1009
# P_0,P_1,P_2,Q_0,Q_1,Q_2, after translation Q_0=0.
VALUES = ((1, 0, 0), (1, 1, 0), (1, 0, 1), (0, 0, 0),
          (-13, -11, -1), (-6, -1, -18))
EDGES = tuple(combinations(range(6), 2))
BIT = {e: 1 << i for i, e in enumerate(EDGES)}
GAP_MASK = sum(BIT[a, b] for a, b in EDGES if (a < 3) == (b < 3))
CELL_MASK = ((1 << len(EDGES)) - 1) ^ GAP_MASK


def dot(v, w):
    return sum(a*b for a, b in zip(v, w)) % PRIME


def cross(v, w):
    return tuple((v[(i+1) % 3]*w[(i+2) % 3] -
                  v[(i+2) % 3]*w[(i+1) % 3]) % PRIME for i in range(3))


LINES = {e: tuple((a-b) % PRIME for a, b in zip(VALUES[e[0]], VALUES[e[1]]))
         for e in EDGES}
assert all(any(v) for v in LINES.values())
for e, f in combinations(EDGES, 2):
    point = cross(LINES[e], LINES[f])
    assert any(point)
    concurrent = {g for g in EDGES if dot(LINES[g], point) == 0}
    expected = {e, f}
    if set(e) & set(f):
        expected = set(combinations(sorted(set(e) | set(f)), 2))
    assert concurrent == expected, (e, f, concurrent)

TRIANGLES = [(sum(BIT[e] for e in combinations(I, 2)),
              cross(LINES[I[:2]], LINES[I[1:]])) for I in combinations(range(6), 3)]


def monomials(point, degree):
    x, y, z = point
    return [pow(x, i, PRIME)*pow(y, j, PRIME)*pow(z, degree-i-j, PRIME) % PRIME
            for i in range(degree+1) for j in range(degree-i+1)]


def rank(rows):
    basis = {}
    for row in rows:
        for pivot, other in basis.items():
            row = [(a - row[pivot]*b) % PRIME for a, b in zip(row, other)]
        if any(row):
            pivot = next(i for i, v in enumerate(row) if v)
            inv = pow(row[pivot], -1, PRIME)
            basis[pivot] = [v*inv % PRIME for v in row]
    return len(basis)


def main():
    modes = [
        ("one gap", BIT[0, 1], 3),
        ("two gaps on one axis", BIT[0, 1] | BIT[1, 2], 6),
        ("three gaps on one axis", BIT[0, 1] | BIT[1, 2] | BIT[0, 2], 13),
        ("all gaps", GAP_MASK, 35),
    ]
    outputs = [Counter() for _ in modes]
    cache = {}
    for heavy in range(1 << len(EDGES)):
        points = tuple(point for mask, point in TRIANGLES if heavy & mask == mask)
        if not points:
            continue
        n = heavy.bit_count()
        for light in range((-2*n) % 3, 16-n, 3):
            degree = (2*n+light)//3 - 3
            key = (points, degree)
            if key not in cache:
                cache[key] = len(points) - (rank(monomials(p, degree) for p in points) if degree >= 0 else 0)
            defect = cache[key]
            if not defect:
                # The rank of homogeneous evaluation cannot drop in larger degree.
                break
            for (_, gaps, _), out in zip(modes, outputs):
                if heavy & GAP_MASK & ~gaps:
                    continue
                free = ((gaps | CELL_MASK) & ~heavy).bit_count()
                if free >= light:
                    out[(n, light, len(points), degree, defect)] += comb(free, light)
    for (name, _, expected), out in zip(modes, outputs):
        print(name)
        for key, count in sorted(out.items()):
            print("  (heavy, light, points, degree, defect)", key, "characters:", count)
        bound = sum(key[-1]*count for key, count in out.items())
        assert bound == expected
        print("  q upper bound:", bound)


if __name__ == "__main__":
    main()
