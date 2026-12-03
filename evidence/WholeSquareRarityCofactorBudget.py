"""Exact polynomial Bézout certificates for the existing eight-root ellipse.

No parameter or candidate search is used. Evaluate the certified identities at
any integer n. The entry 200000*n**2 is only a placeholder in the ordinary
determinants, with its cube excluded by the existing progression certificate.
"""

from functools import reduce
from itertools import combinations
from math import lcm

from sympy import Matrix, Poly, QQ, ZZ, symbols


n = symbols("n")
pairs = list(combinations(range(3), 2))
coefficients = [
    (26048, 26048, -21904), (136456, 168424, 46546),
    (113220, 178932, 45177), (103452, 80364, -12321),
    (181596, 414252, 220335), (195064, 418840, 221038),
    (140676, 1332, -20535), (157048, 35224, -2738),
]
roots = [a*n**2 + b*n + c for a, b, c in coefficients]
grid = [
    [roots[0], roots[3], roots[4]],
    [roots[2], roots[1], roots[5]],
    [roots[6], roots[7], 200000*n**2],
]
transposed = list(map(list, zip(*grid)))
axis_pairs = [(axis[i][0], axis[j][0]) for axis in (grid, transposed) for i, j in pairs]
norms = [x*x + x*y + y*y for x, y in axis_pairs]
steps = [
    [axis[j][k] - axis[i][k] for k in range(3)]
    for axis in (grid, transposed)
    for i, j in pairs
]


def bezout_constant(*expressions):
    """Return a positive integer in the ideal generated over Z[n]."""
    polynomials = [Poly(e, n, domain=QQ) for e in expressions]
    current = polynomials[0]
    multiples = [Poly(1, n, domain=QQ)]
    for poly in polynomials[1:]:
        a, b, current = current.gcdex(poly)
        multiples = [a * m for m in multiples] + [b]
    assert current == Poly(1, n, domain=QQ)
    constant = lcm(*(int(v.q) for m in multiples for v in m.all_coeffs()))
    integral = [(m * constant).set_domain(ZZ) for m in multiples]
    certified = sum(
        (m * f.set_domain(ZZ) for m, f in zip(integral, polynomials)),
        Poly(0, n, domain=ZZ),
    )
    assert certified == Poly(constant, n, domain=ZZ)
    return constant


def mixed(i, j):
    return grid[i][j+1] + grid[i+1][j] - grid[i][j] - grid[i+1][j+1]


def main():
    det = Matrix(grid).det()
    minor = mixed(0, 0)*mixed(1, 1) - mixed(0, 1)*mixed(1, 0)
    assert Poly(det, n).LC() > 0 and Poly(minor, n).LC() > 0

    finite_charges = {
        "strip roots": [bezout_constant(x, y) for x, y in axis_pairs],
        "norm and root": [bezout_constant(q, r) for q in norms for row in grid for r in row],
        "norm and determinant": [bezout_constant(q, d) for q in norms for d in (det, minor)],
        "norm and two agreements": [
            bezout_constant(q, a, b)
            for q in norms
            for line in steps
            for a, b in combinations(line, 2)
        ],
    }
    bad = lcm(3, *(d for values in finite_charges.values() for d in values))
    at_minus_one = reduce(lambda a, b: a*b, (int(q.subs(n, -1)) for q in norms), 1)
    assert at_minus_one > 0
    progression = 31*7956092618920002103528687187924090880 * bad * at_minus_one
    for name, values in finite_charges.items():
        print(f"{name}: {len(values)} integral identities")
    print(f"bad-prime modulus: {bad.bit_length()} bits")
    print(f"norm product at -1: {at_minus_one}")
    print(f"progression modulus: {progression.bit_length()} bits")
    print(f"determinant leading coefficients: {Poly(det, n).LC()}, {Poly(minor, n).LC()}")


if __name__ == "__main__":
    main()
