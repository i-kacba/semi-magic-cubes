"""Exact checks of the two global_descent notes. Uses only Python's standard library."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, prod


def quadratic(u, v):
    return u * u + u * v + v * v


def permutation_sign(order):
    inversions = sum(x > y for x, y in combinations(order, 2))
    return (-1) ** inversions


def determinant_terms(matrix):
    for order in permutations(range(3)):
        yield permutation_sign(order) * prod(matrix[i][j] for i, j in enumerate(order))


def check_identities():
    # Four evaluations in each variable determine every polynomial of degree at
    # most three separately in each variable.
    for a, b, c, d in product(range(4), repeat=4):
        m = b + c - a - d
        residual = m * quadratic(d + m, d) - 3 * (b - a) * (c - a) * (b + c)
        assert residual == b**3 + c**3 - a**3 - d**3

    def coefficient(k, l):
        falling = prod((Fraction(1, 3) - n for n in range(k + l)), start=Fraction(1))
        return falling / (factorial(k) * factorial(l))

    matrix = [[coefficient(k, l) for l in range(3)] for k in range(3)]
    assert sum(max(term, 0) for term in determinant_terms(matrix)) == Fraction(62, 729)


def valuation(n, prime, precision):
    for exponent in range(precision):
        if n % prime:
            return exponent
        n //= prime
    return precision


def lift_unit_cube(value, residue, prime, precision):
    modulus = prime
    root = residue
    assert (root**3 - value) % modulus == 0
    for _ in range(1, precision):
        correction = ((value - root**3) // modulus) * pow(3 * root**2, -1, prime)
        root += (correction % prime) * modulus
        modulus *= prime
    assert (value - root**3) % modulus == 0
    return root


def check_split_rectangles():
    for prime in (7, 13, 19, 31):
        phases = [z for z in range(1, prime) if z**3 % prime == 1]
        h_gap, v_gap = prime**2, 2 * prime**3
        cubes = (1, 1 + h_gap, 1 + v_gap, 1 + h_gap + v_gap)
        for residues in product(phases, repeat=4):
            a, b, c, d = [lift_unit_cube(n, r, prime, 9) for n, r in zip(cubes, residues)]
            horizontal = (a - b) % prime == (c - d) % prime == 0
            vertical = (a - c) % prime == (b - d) % prime == 0
            assert valuation(b + c - a - d, prime, 9) == 2 * horizontal + 3 * vertical


def check_other_primes():
    for prime, exponent, precision in ((2, 3, 12), (3, 5, 11), (5, 2, 11)):
        h_gap, v_gap = prime**exponent, 2 * prime**exponent
        cubes = (1, 1 + h_gap, 1 + v_gap, 1 + h_gap + v_gap)
        if prime == 3:
            # A unit cube mod 3^k determines its root mod 3^(k-1).
            modulus = 3**precision
            roots = []
            for cube in cubes:
                choices = [r for r in range(1, modulus // 3, 3) if (r**3 - cube) % modulus == 0]
                assert len(choices) == 1
                roots.append(choices[0])
            precision -= 1
        else:
            roots = [lift_unit_cube(n, 1, prime, precision) for n in cubes]
        a, b, c, d = roots
        expected = valuation(h_gap, prime, precision) + valuation(v_gap, prime, precision)
        if prime == 2:
            expected += valuation(b + c, prime, precision)
        if prime == 3:
            expected -= 2
        assert expected < precision
        assert valuation(b + c - a - d, prime, precision) == expected


def check_determinants():
    prime, precision = 7, 20
    rows = (0, prime**3, prime**3 + prime)
    cols = (1, 1 + prime**2, 1 + prime + prime**2)

    def credit(nodes, phases):
        total = 0
        for i, k in combinations(range(3), 2):
            ratios = {x * pow(y, -1, prime) % prime for x, y in zip(phases[i], phases[k])}
            if len(ratios) == 1:
                total += valuation(nodes[k] - nodes[i], prime, precision)
        return total

    # Fix the row and column phases along the top row and left column.
    # The remaining four entries describe all 81 classes.
    for interior in product((1, 2, 4), repeat=4):
        phases = ((1, 1, 1), (1, *interior[:2]), (1, *interior[2:]))
        matrix = [
            [lift_unit_cube(a + b, phases[i][j], prime, precision) for j, b in enumerate(cols)]
            for i, a in enumerate(rows)
        ]
        bound = credit(rows, phases) + credit(cols, list(zip(*phases)))
        assert bound < precision
        assert valuation(sum(determinant_terms(matrix)), prime, precision) >= bound


def check_determinant_at_three():
    precision = 18

    def lift(cube):
        root = 1 if cube % 3 == 1 else -1
        assert (cube - root**3) % 9 == 0
        for exponent in range(1, precision):
            step = 3**exponent
            correction = (cube - root**3) // (3 * step)
            root += (correction % 3) * step  # root^2 = 1 mod 3
        assert (cube - root**3) % 3**(precision + 1) == 0
        return root

    for cols in ((1, 1 + 3**3, 1 + 3**3 + 9), (1, -1, 1 + 9)):
        rows = (0, 3**4, 3**4 + 9)
        matrix = [[lift(a + b) for b in cols] for a in rows]
        gaps = [b - a for nodes in (rows, cols) for a, b in combinations(nodes, 2)]
        bound = sum(valuation(gap, 3, precision) - 1 for gap in gaps if gap % 3 == 0)
        assert bound < precision
        assert valuation(sum(determinant_terms(matrix)), 3, precision) >= bound


if __name__ == "__main__":
    check_identities()
    check_split_rectangles()
    check_other_primes()
    check_determinants()
    check_determinant_at_three()
    print("Rectangle identity and determinant constant confirmed.")
    print("Split valuations confirmed for all 81 phases at each of 7, 13, 19 and 31.")
    print("The 2-, 3- and 5-adic mixed differences have the stated valuations.")
    print("All 81 normalized phase arrays satisfy determinant divisibility modulo 7^20.")
    print("The determinant credit at 3 holds for one-block and two-block lifts modulo 3^18.")

