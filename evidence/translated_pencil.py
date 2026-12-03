"""Exact checks of the translated-pencil identities on the controls.

Run: python3 -B translated_pencil.py

The identities hold for every additive grid of numbers, so they hold for the two
full rows of the source example, the eight-cube square of the README, and the grid
1..9, which contains no nontrivial cube. Polynomials are coefficient lists,
highest degree first.
"""
from fractions import Fraction


def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def from_roots(roots):
    poly = [1]
    for r in roots:
        poly = pmul(poly, [1, -r])
    return poly


def in_cubes(poly):
    """g(S) -> g(T^3)."""
    out = []
    for i, c in enumerate(poly):
        out += [c] if i == len(poly) - 1 else [c, 0, 0]
    return out


def det(rows):
    m = [[Fraction(x) for x in r] for r in rows]
    n, d = len(m), Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c]), None)
        if p is None:
            return Fraction(0)
        if p != c:
            m[c], m[p], d = m[p], m[c], -d
        d *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            for k in range(c, n):
                m[r][k] -= f * m[c][k]
    return d


def res(a, b):
    m, n = len(a) - 1, len(b) - 1
    sylv = [[0] * i + a + [0] * (n - 1 - i) for i in range(n)]
    sylv += [[0] * i + b + [0] * (m - 1 - i) for i in range(m)]
    return det(sylv)


def disc(a):
    n = len(a) - 1
    der = [c * (n - i) for i, c in enumerate(a[:-1])]
    return (-1) ** (n * (n - 1) // 2) * res(a, der) / a[0]


def emul(u, v):
    """(a + b w)(c + d w) in Z[w], w^2 = -1 - w."""
    a, b = u
    c, d = v
    return (a * c - b * d, a * d + b * c - b * d)


def check(label, ok):
    print(f"{label}: {'ok' if ok else 'FAILED'}")
    assert ok


def rows_identities(label, r0, r1):
    p0, p1 = from_roots([x ** 3 for x in r0]), from_roots([x ** 3 for x in r1])
    for r, p in ((r0, p0), (r1, p1)):
        check(f"{label} row {r}: disc P(T^3) = -3^9 P(0)^2 (disc P)^3",
              disc(in_cubes(p)) == -3 ** 9 * p[-1] ** 2 * disc(p) ** 3)
    check(f"{label}: Res(P0(T^3), P1(T^3)) = Res(P0, P1)^3",
          res(in_cubes(p0), in_cubes(p1)) == res(p0, p1) ** 3)
    a = r0[0] ** 3 - r1[0] ** 3          # A_0 - A_1
    b = [x ** 3 - r0[0] ** 3 for x in r0]  # B_j - B_0
    closed = a ** 3
    for j in range(3):
        for l in range(j + 1, 3):
            closed *= a ** 2 - (b[j] - b[l]) ** 2
    check(f"{label}: Res(P0, P1) = (A0-A1)^3 prod((A0-A1)^2-(Bj-Bl)^2)", res(p0, p1) == closed)
    rational, eis = 1, (1, 0)
    for x in r0:
        for y in r1:
            rational *= x - y
            eis = emul(eis, (x, -y))  # x - w y
    norm = eis[0] ** 2 - eis[0] * eis[1] + eis[1] ** 2
    check(f"{label}: Res(P0, P1) = Res(f0, f1) N(prod(x0j - w x1l))", res(p0, p1) == rational * norm)


def transversal_identities(label, square):
    rows = [square[i][0] * square[i][1] * square[i][2] for i in range(3)]
    cols = [square[0][j] * square[1][j] * square[2][j] for j in range(3)]
    sums = {sum(r) for r in square} | {sum(square[i][j] for i in range(3)) for j in range(3)}
    check(f"{label}: semi-magic", len(sums) == 1)
    check(f"{label}: sum of row products = sum of column products", sum(rows) == sum(cols))
    check(f"{label}: product of row products = product of column products",
          rows[0] * rows[1] * rows[2] == cols[0] * cols[1] * cols[2])


rows_identities("source rows", [72, 165, 618], [115, 178, 619])
# The grid 1..9 is additive with A = (0,3,6), B = (1,2,3). Its rows are cube values of
# irrational roots, so only the cube-value identities apply; feed them via exact cubes.
for r in ([1, 2, 3], [4, 5, 6]):
    p = from_roots(r)
    check(f"grid 1..9 row {r}: disc P(T^3) = -3^9 P(0)^2 (disc P)^3",
          disc(in_cubes(p)) == -3 ** 9 * p[-1] ** 2 * disc(p) ** 3)
transversal_identities("eight-cube square", [[72 ** 3, 678 ** 3, 619 ** 3],
                                             [178 ** 3, 618 ** 3, 675 ** 3],
                                             [543202659, 115 ** 3, 165 ** 3]])
transversal_identities("grid 1..9 as a semi-magic square", [[1, 6, 8], [9, 2, 4], [5, 7, 3]])
