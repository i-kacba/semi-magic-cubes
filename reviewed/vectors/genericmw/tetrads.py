#!/usr/bin/env python3
"""Certify the generic upper bound for conics through four bitangent contacts."""

from itertools import combinations

P = 101
CELLS = tuple((i, j) for i in range(3) for j in range(3))
# (m, r, s, t, u) as linear forms on the plane, with M_ij = m + R_i + C_j.
PLANE = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (13, 11, 1), (6, 1, 18))
MONOMIALS = ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))


def rank(rows):
    basis = {}
    for row in rows:
        row = tuple(x % P for x in row)
        for pivot, other in basis.items():
            row = tuple((a - row[pivot] * b) % P for a, b in zip(row, other))
        if any(row):
            pivot = next(i for i, a in enumerate(row) if a)
            inv = pow(row[pivot], -1, P)
            basis[pivot] = tuple(a * inv % P for a in row)
    return len(basis)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right)) % P


def cross(a, b):
    return tuple((a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3]) % P
                 for i in range(3))


def arms(i, j):
    return [(i, k) for k in range(3) if k != j] + [(k, j) for k in range(3) if k != i]


def product(a, b):
    """Product of two binary linear forms in the order x^2, xy, y^2."""
    return (a[0] * b[0], a[0] * b[1] + a[1] * b[0], a[1] * b[1])


def contact_rows(cell, lines):
    line = lines[cell]
    pivot = next(i for i, a in enumerate(line) if a)
    vectors = []
    for i in range(3):
        if i != pivot:
            v = [0, 0, 0]
            v[i] = line[pivot]
            v[pivot] = -line[i]
            vectors.append(v)
    v, w = vectors
    b1, b2, e1, e2 = [tuple(dot(lines[a], u) for u in vectors) for a in arms(*cell)]
    q = tuple((a - b) % P for a, b in zip(product(b1, b2), product(e1, e2)))
    assert (q[1] ** 2 - 4 * q[0] * q[2]) % P, cell
    restrictions = [product((v[a], w[a]), (v[b], w[b])) for a, b in MONOMIALS]
    pivot = next(i for i, a in enumerate(q) if a)
    return [tuple(q[pivot] * coeff[i] - q[i] * coeff[pivot] for coeff in restrictions)
            for i in range(3) if i != pivot]


def main():
    m, r, s, t, u = PLANE
    zero = (0, 0, 0)
    lines = {(i, j): tuple(a + b + c for a, b, c in zip(m, (zero, r, s)[i], (zero, t, u)[j]))
             for i, j in CELLS}
    for a, b, c in combinations(CELLS, 3):
        assert rank([lines[a], lines[b], lines[c]]) == 3, (a, b, c)
    for a, b in combinations(CELLS, 2):
        point = cross(lines[a], lines[b])
        a1, a2, a3, a4 = [dot(lines[cell], point) for cell in arms(*a)]
        assert (a1 * a2 - a3 * a4) % P, (a, b)
    rows = {cell: contact_rows(cell, lines) for cell in CELLS}
    counts = {}
    deficient = set()
    for tetrad in combinations(CELLS, 4):
        r = rank([row for cell in tetrad for row in rows[cell]])
        counts[r] = counts.get(r, 0) + 1
        if r < 6:
            deficient.add(frozenset(tetrad))
    assert counts == {5: 9, 6: 117}, counts
    assert deficient == {frozenset(arms(*cell)) for cell in CELLS}
    print(f"p={P}; rank histogram {counts}; low-rank tetrads are the nine cell arm sets")


if __name__ == "__main__":
    main()
