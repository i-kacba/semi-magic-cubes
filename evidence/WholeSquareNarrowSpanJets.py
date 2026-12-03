"""Rank certificate for Taylor jets of homogeneous root polynomials at 1."""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb, isqrt
from random import Random


MODULUS = 1_000_003
assert all(MODULUS % d for d in range(2, isqrt(MODULUS) + 1))

PERMUTATIONS = [
    (p, (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3)))
    for p in permutations(range(3))
]
ACTION = [
    (tuple(3 * p[i] + q[j] for i in range(3) for j in range(3)), rp * rq)
    for p, rp in PERMUTATIONS
    for q, rq in PERMUTATIONS
]


def orbit_basis(degree, alternating):
    monomials = combinations_with_replacement(range(9), degree)
    if not alternating:
        return [{m: 1} for m in monomials]

    result, seen = [], set()
    for m in monomials:
        if m in seen:
            continue
        orbit = {}
        valid = True
        for perm, sign in ACTION:
            key = tuple(sorted(perm[i] for i in m))
            if key in orbit and orbit[key] != sign:
                valid = False
            orbit[key] = sign
        seen.update(orbit)
        if valid:
            result.append(orbit)
    return result


def insert(row, basis):
    row = [x % MODULUS for x in row]
    for pivot, other in sorted(basis.items()):
        factor = row[pivot]
        if factor:
            row = [(x - factor * y) % MODULUS for x, y in zip(row, other)]
    for pivot, value in enumerate(row):
        if value:
            inverse = pow(value, -1, MODULUS)
            basis[pivot] = [(x * inverse) % MODULUS for x in row]
            break


def ideal_rank(degree, orbits):
    coordinates = {m: (k, s) for k, orb in enumerate(orbits) for m, s in orb.items()}
    basis = {}
    if degree >= 3:
        for m in combinations_with_replacement(range(9), degree - 3):
            for i, j in [(1, 1), (1, 2), (2, 1), (2, 2)]:
                row = [0] * len(orbits)
                for k, sign in [(3 * i + j, 1), (0, 1), (3 * i, -1), (j, -1)]:
                    term = tuple(sorted((*m, k, k, k)))
                    if term in coordinates:
                        column, phase = coordinates[term]
                        row[column] += sign * phase
                insert(row, basis)
    return len(basis)


def directions(n):
    rng = Random(741)
    anchors = [
        ((1, 4), (2, 8)), ((1, 3), (4, 9)), ((1, 5), (3, 7)),
        ((2, 7), (1, 9)), ((2, 5), (3, 11)), ((3, 8), (2, 9)),
        ((2, 3), (4, 7)), ((1, 2), (4, 9)), ((1, 7), (5, 8)),
        ((2, 4), (9, 17)), ((3, 11), (4, 17)), ((7, 19), (11, 23)),
    ]
    for _ in range(max(0, n - len(anchors))):
        anchors.append(tuple(sorted(rng.sample(range(1, 97), 2)) for _ in range(2)))
    return [
        tuple(i + j for i in (0, *vert) for j in (0, *horiz))
        for vert, horiz in anchors[:n]
    ]


def jets(orbits, shifts, depth):
    @lru_cache(None)
    def single(exponent, shift):
        out = [1]
        for n in range(depth):
            out.append(out[-1] * shift * (exponent - 3 * n) % MODULUS)
        return out

    @lru_cache(None)
    def monomial(m):
        out = [1] + [0] * depth
        for idx, exponent in Counter(m).items():
            terms = single(exponent, shifts[idx])
            out = [
                sum(comb(n, j) * out[n - j] * terms[j] for j in range(n + 1)) % MODULUS
                for n in range(depth + 1)
            ]
        return out

    result = []
    for orbit in orbits:
        coeffs = [0] * (depth + 1)
        for m, sign in orbit.items():
            for n, x in enumerate(monomial(m)):
                coeffs[n] = (coeffs[n] + sign * x) % MODULUS
        result.append(coeffs)
    return result


def certify(degree, alternating, samples):
    orbits = orbit_basis(degree, alternating)
    ideal = ideal_rank(degree, orbits)
    samples = [jets(orbits, p, 3 * degree) for p in directions(samples)]
    basis = {}
    for n in range(3 * degree + 1):
        for matrix in samples:
            insert([column[n] for column in matrix], basis)
        if len(basis) + ideal == len(orbits):
            break
    assert len(basis) + ideal == len(orbits)
    mode = "alternating" if alternating else "all"
    print(f"{mode:11s} degree {degree} dimension {len(orbits):3d}"
          f" ideal {ideal:2d} jet {len(basis):3d} through order {n:2d}")


if __name__ == "__main__":
    for d in range(2, 7):
        certify(d, alternating=True, samples=12)
    for d in (2, 3):
        certify(d, alternating=False, samples=64)
