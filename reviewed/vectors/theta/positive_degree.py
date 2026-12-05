"""Count positive hexahedral labels on a real marked cubic surface exactly."""
from collections import Counter, deque
from functools import reduce
from itertools import combinations
from math import gcd

LABELS = tuple(range(6))
TRIPLES = tuple(combinations(LABELS, 3))
PARTITIONS = tuple(t for t in TRIPLES if 0 in t)


def cross(a, b):
    return tuple(a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in range(3))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def bracket(points, triple):
    a, b, c = (points[i] for i in triple)
    return dot(a, cross(b, c))


def complement(triple):
    return tuple(i for i in LABELS if i not in triple)


def invariant(points, triple):
    sign = (-1)**sum(i-j for j, i in enumerate(triple))
    return sign*bracket(points, triple)*bracket(points, complement(triple))


def positive(points, triple):
    omitted = invariant(points, triple)
    return all(invariant(points, tuple(sorted((*pair, j))))*omitted < 0
               for pair in combinations(triple, 2) for j in complement(triple))


def primitive(a):
    content = reduce(gcd, a)
    assert content
    return tuple(x//content for x in a)


def move(h, es, points, triple):
    i, j, k = triple
    a, b, c = (points[l] for l in triple)
    rows = cross(b, c), cross(c, a), cross(a, b)
    axes = tuple(tuple(int(l == m) for l in range(3)) for m in range(3))
    new_h = tuple(2*x-y-z-t for x, y, z, t in zip(h, es[i], es[j], es[k]))
    new_es = list(es)
    new_points = list(points)
    for axis, l in zip(axes, triple):
        others = [m for m in triple if m != l]
        new_es[l] = tuple(x-y-z for x,y,z in zip(h, *(es[m] for m in others)))
        new_points[l] = axis
    for l in complement(triple):
        x,y,z = (dot(row, points[l]) for row in rows)
        new_points[l] = primitive((y*z,x*z,x*y))
    return new_h, tuple(new_es), tuple(new_points)


def check(points):
    basis = tuple(tuple(int(i == j) for j in range(7)) for i in range(7))
    pending = deque([(basis[0], basis[1:], points)])
    seen = set()
    count = Counter()
    while pending:
        h, es, points = pending.popleft()
        key = tuple(sorted(es))
        if key in seen:
            continue
        seen.add(key)
        assert all(bracket(points, t) for t in TRIPLES)
        conic = [tuple(x*y for x, y in [(a,a),(b,b),(c,c),(a,b),(a,c),(b,c)])
                 for a,b,c in points]
        # Integer determinant via the Leibniz formula, used only once per sixer.
        from itertools import permutations
        assert sum((-1)**sum(p[i]>p[j] for i,j in combinations(LABELS,2)) *
                   reduce(lambda a,b: a*b, (conic[i][p[i]] for i in LABELS), 1)
                   for p in permutations(LABELS))
        count[sum(positive(points,t) for t in PARTITIONS)] += 1
        pending.extend(move(h, es, points, t) for t in TRIPLES)
    assert len(seen) == 72
    print(dict(sorted(count.items())))
    print('positive pairs (double-six, omitted trope):', sum(k*n for k,n in count.items())//2)


if __name__ == '__main__':
    axes = ((1,0,0), (0,1,0), (0,0,1), (1,1,1))
    check(axes + ((1,2,4), (1,5,8)))
    check(axes + ((1,4,-3), (3,-2,7)))
