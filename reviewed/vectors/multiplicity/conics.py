"""Finite-field minor certificate for the nine bitangents of the grid quartic."""

from collections import Counter
from itertools import combinations, product

from gaps import LINES, PRIME, cross, dot, rank

CELLS = tuple(product(range(3), repeat=2))
LINES = {(i, j): LINES[i, j+3] for i, j in CELLS}


def arms(i, j):
    return [(i, k) for k in range(3) if k != j] + [(k, j) for k in range(3) if k != i]


def binary_product(v, w):
    return (v[0]*w[0], v[0]*w[1] + v[1]*w[0], v[1]*w[1])


def conic_conditions(cell):
    line = LINES[cell]
    pivot = next(i for i, a in enumerate(line) if a)
    basis = []
    for i in range(3):
        if i != pivot:
            v = [0, 0, 0]
            v[i] = line[pivot]
            v[pivot] = -line[i]
            basis.append(v)
    a, b, c, d = [tuple(dot(LINES[e], v) for v in basis) for e in arms(*cell)]
    q = tuple((x-y) % PRIME for x, y in zip(binary_product(a, b), binary_product(c, d)))
    assert (q[1]**2 - 4*q[0]*q[2]) % PRIME
    variables = list(zip(*basis))
    monomials = [binary_product(variables[i], variables[j])
                 for i in range(3) for j in range(i, 3)]
    p = next(i for i, coeff in enumerate(q) if coeff)
    return [[(q[p]*m[i] - q[i]*m[p]) % PRIME for m in monomials]
            for i in range(3) if i != p]


def main():
    for a, b in combinations(CELLS, 2):
        pt = cross(LINES[a], LINES[b])
        e, f, g, h = [dot(LINES[c], pt) for c in arms(*a)]
        assert (e*f - g*h) % PRIME, (a, b)
    conditions = {c: conic_conditions(c) for c in CELLS}
    counts = Counter()
    deficient = []
    for cells in combinations(CELLS, 4):
        r = rank(row for c in cells for row in conditions[c])
        counts[r] += 1
        if r < 6:
            deficient.append(frozenset(cells))
    assert counts == {5: 9, 6: 117}
    assert set(deficient) == {frozenset(arms(*c)) for c in CELLS}
    print(f"p={PRIME}, four-bitangent conic condition ranks: {dict(sorted(counts.items()))}")
    print("The nine defects are precisely the nine sets of cell arms.")


if __name__ == "__main__":
    main()
