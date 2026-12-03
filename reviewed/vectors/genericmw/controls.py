#!/usr/bin/env python3
"""Check the affine formulas in the two number fields and the descent certificate."""

from itertools import combinations, permutations, product
from math import isqrt, prod

MISSING = 543202659
PERMS = tuple(permutations(range(3)))
CELLS = tuple(product(range(3), repeat=2))


class Element(tuple):
    """Integer coefficients in the basis theta^i omega^j, i < 3 and j < 2."""

    def __new__(cls, value):
        if isinstance(value, int):
            value = (value, 0, 0, 0, 0, 0)
        return super().__new__(cls, value)

    def __add__(self, other):
        return Element(a + b for a, b in zip(self, Element(other)))

    __radd__ = __add__

    def __neg__(self):
        return Element(-a for a in self)

    def __sub__(self, other):
        return self + (-Element(other))

    def __rsub__(self, other):
        return Element(other) + (-self)

    def __mul__(self, other):
        out = [0] * 6
        for i, a in enumerate(self):
            if not a:
                continue
            for j, b in enumerate(Element(other)):
                if not b:
                    continue
                theta, omega = i // 2 + j // 2, i % 2 + j % 2
                coefficient = a * b
                if theta >= 3:
                    theta -= 3
                    coefficient *= MISSING
                if omega == 2:
                    out[2 * theta] -= coefficient
                    out[2 * theta + 1] -= coefficient
                else:
                    out[2 * theta + omega] += coefficient
        return Element(out)

    __rmul__ = __mul__

    def __pow__(self, power):
        return prod((self for _ in range(power)), start=Element(1))


OMEGA = Element((0, 1, 0, 0, 0, 0))
THETA = Element((0, 0, 1, 0, 0, 0))
RHO = 1 + 2 * OMEGA
REAL_ROOTS = tuple(tuple(Element(a) for a in row) for row in ((72, 165, 618), (115, 178, 619), (675, 678, THETA)))
EISENSTEIN_A = (
    (Element(-10), -2 + 2 * OMEGA, 2 - 2 * OMEGA),
    (4 - 4 * OMEGA, -7 + OMEGA, -8 + OMEGA),
    (-4 + 4 * OMEGA, 1 - 8 * OMEGA, 1 - 7 * OMEGA),
)
EISENSTEIN_ROOTS = tuple(tuple(EISENSTEIN_A[(1 + i + 2 * j) % 3][(i + j) % 3] for j in range(3))
                         for i in range(3))


def point_data(roots):
    matrix = tuple(tuple(c ** 3 for c in row) for row in roots)
    ps = tuple(row[0] for row in matrix)
    qs = tuple(matrix[0][0] - x for x in matrix[0])
    assert all(matrix[i][j] == ps[i] - qs[j] for i, j in CELLS)
    linear, quadratic, cubic = (sum(prod(terms) for terms in combinations(ps, k)) -
                                sum(prod(terms) for terms in combinations(qs, k)) for k in (1, 2, 3))
    disc = quadratic ** 2 - 4 * linear * cubic
    zs = []
    for i, j in CELLS:
        row = tuple(roots[i][k] for k in range(3) if k != j)
        col = tuple(roots[k][j] for k in range(3) if k != i)
        u = prod(row) * prod(col)
        ell = prod(row) ** 3 + prod(col) ** 3 - linear * matrix[i][j]
        zs.append((u, ell))
    return disc, zs


def point_check(label, roots, expected):
    disc, zs = point_data(roots)
    assert disc == Element(expected) and disc != Element(0)
    e_points = set()
    e_prime_points = set()
    units = tuple(OMEGA ** i for i in range(3))
    for u, ell in zs:
        for phase, sign in product(units, (1, -1)):
            e_points.add((4 * phase * u, 4 * sign * ell))
    for pi in PERMS:
        pairs = tuple(roots[i][pi[j]] * roots[j][pi[i]] for i, j in combinations(range(3), 2))
        for phases in product(units, repeat=3):
            a, b, c = (x * phase for x, phase in zip(pairs, phases))
            s1, s2, s3 = a + b + c, a * b + b * c + c * a, a * b * c
            h, n = s1 ** 2 - s2, s1 ** 3 - s1 * s2 - s3
            assert 4 * h ** 3 - 3 * n ** 2 == disc
            for sign in (1, -1):
                e_points.add((-4 * h, 4 * sign * RHO * n))
                e_prime_points.add((12 * h, 36 * sign * n))
    for x, y in e_points:
        assert y ** 2 == x ** 3 + 16 * disc
        e_prime_points.add((-3 * x, -3 * RHO * y))
    for x, y in e_prime_points:
        assert y ** 2 == x ** 3 - 432 * disc
    assert len(e_points) == len(e_prime_points)
    print(f"{label}: D={expected}; {len(e_points)} distinct affine values on each model")


def descent_check():
    disc, zs = point_data(REAL_ROOTS)
    d = disc[0]
    assert 815 ** 3 < MISSING < 816 ** 3
    assert d < 0 and isqrt(-3 * d) ** 2 != -3 * d
    # p, image of theta, image of sqrt(D), primitive cube root of unity.
    places = [(13, 10, 6, 3), (19, 10, 7, 7), (271, 26, 99, 28), (331, 287, 40, 31)]
    rows = []
    for p, theta, delta, omega in places:
        assert p % 3 == 1 and all(p % k for k in range(2, isqrt(p) + 1))
        assert (theta ** 3 - MISSING) % p == (delta ** 2 - d) % p == 0
        assert omega != 1 and pow(omega, 3, p) == 1
        assert theta % p and delta % p
        logs = {pow(omega, i, p): i for i in range(3)}
        row = []
        for _, ell in zs:
            assert all(ell[i] == 0 for i in (1, 3, 5))
            value = 4 * (sum(ell[2 * i] * theta ** i for i in range(3)) - delta)
            assert value % p
            row.append(logs[pow(value, (p - 1) // 3, p)])
        assert all(sum(row[3 * i + pi[i]] for i in range(3)) % 3 == 0 for pi in PERMS)
        rows.append(row)
    determinant = sum((-1) ** sum(pi[i] > pi[j] for i, j in combinations(range(4), 2)) *
                      prod(rows[i][pi[i]] for i in range(4)) for pi in permutations(range(4)))
    assert determinant == -4, determinant
    print(f"Cubic descent: rank 4; first-four-column determinant {determinant}; rows {rows}")


if __name__ == "__main__":
    point_check("Real cubic control (+ omega for CM phases)", REAL_ROOTS, -233349566335403570674885634751)
    point_check("Eisenstein control", EISENSTEIN_ROOTS, -106875777024)
    descent_check()
