"""Eliminate additive-grid variables for four repeated root-ratio pairs."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations

from zeta_descent import factor_int


ZERO = ()
ONE = (1,)
T = (0, 1)


def polynomial(coefficients):
    coefficients = list(coefficients)
    while coefficients and not coefficients[-1]:
        coefficients.pop()
    return tuple(coefficients)


def add(left, right, sign=1):
    return polynomial((left[i] if i < len(left) else 0)
                      + sign * (right[i] if i < len(right) else 0)
                      for i in range(max(len(left), len(right))))


def multiply(left, right):
    if not left or not right:
        return ZERO
    values = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            values[i + j] += a * b
    return tuple(values)


def patterns(cells):
    if not cells:
        yield ()
        return
    first, *others = cells
    for second in others:
        rest = tuple(cell for cell in others if cell != second)
        for tail in patterns(rest):
            yield ((first, second), *tail)
            if first % 3 > second % 3:
                yield ((second, first), *tail)


PERMUTATIONS = {
    n: [(p, (-1) ** sum(a > b for i, a in enumerate(p) for b in p[i + 1:]))
        for p in permutations(range(n))]
    for n in range(1, 5)
}


def determinant(rows):
    result = ZERO
    for permutation, sign in PERMUTATIONS[len(rows)]:
        product = ONE
        for row, j in zip(rows, permutation):
            product = multiply(product, row[j])
            if not product:
                break
        result = add(result, product, sign)
    return result


def system(pairs, singleton):
    positions = [None] * 9
    for j, (a, b) in enumerate(pairs):
        positions[a], positions[b] = (j, ONE), (j, T)
    positions[singleton] = (4, ONE)
    rows = []
    for i in (1, 2):
        for j in (1, 2):
            row = [ZERO] * 5
            for cell, sign in ((0, 1), (3*i + j, 1), (3*i, -1), (j, -1)):
                column, weight = positions[cell]
                row[column] = add(row[column], weight, sign)
            rows.append(tuple(row))
    return tuple(rows), positions


def cofactor_kernel(rows):
    return tuple(multiply(((-1) ** j,), determinant([row[:j] + row[j+1:]
                                                     for row in rows]))
                 for j in range(5))


def shift_one(poly):
    value = ZERO
    for coefficient in reversed(poly):
        value = add(multiply(value, (1, 1)), (coefficient,) if coefficient else ZERO)
    return value


def sign_at_positive_parameters(poly):
    shifted = shift_one(poly)
    if not shifted:
        return 0
    if all(c >= 0 for c in shifted):
        return 1
    if all(c <= 0 for c in shifted):
        return -1
    return None


ORDER = [(a, b) for a in range(9) for b in range(a + 1, 9) if a % 3 <= b % 3]


def candidate(rows, positions):
    kernel = cofactor_kernel(rows)
    if not any(kernel):
        return "rank_below_four", kernel
    if not any(0 < abs(next(c for c in poly if c)) < 8 for poly in kernel if poly):
        return "possible_rank_drop", kernel
    if not all(kernel):
        return "zero_entry", kernel
    values = tuple(multiply(kernel[column], weight) for column, weight in positions)
    if len(set(values)) < 9:
        return "identical_entries", kernel
    constraints = (*values, *(add(values[b], values[a], -1) for a, b in ORDER))
    signs = {sign_at_positive_parameters(poly) for poly in constraints}
    if 0 in signs or {-1, 1} <= signs:
        return "monotone_order_impossible", kernel
    if any(sign_at_positive_parameters(multiply(poly, other)) == -1
           for i, poly in enumerate(constraints) for other in constraints[:i]):
        return "monotone_order_impossible", kernel
    coefficient = diagonal_obstruction(kernel)
    if coefficient is not None:
        return f"diagonal_obstruction_{coefficient}", kernel
    entries = {unsigned(primitive_at_zero(poly)) for poly in kernel}
    if any(multiply(a, (1, 1)) == multiply(b, (1, 0, 1)) for a, b in permutations(entries, 2)):
        return "even_power_obstruction", kernel
    return "survivor", kernel


def subtract_signature(left, right, scale=1):
    differences = {key: (left.get(key, 0) - scale * right.get(key, 0)) % 3
                   for key in left.keys() | right.keys()}
    return {key: value for key, value in differences.items() if value}


def primitive_at_zero(poly):
    return poly[next(i for i, c in enumerate(poly) if c):]


def unsigned(poly):
    return poly if poly[-1] > 0 else tuple(-value for value in poly)


def diagonal_obstruction(kernel):
    # Any T-power is a rational cube. After cancelling the common lowest
    # power, at least two of the terms in a three-term relation start at T^0.
    entries = {unsigned(primitive_at_zero(poly)) for poly in kernel}
    for coefficient in (1, 3):
        scaled = {tuple(coefficient * value for value in poly) for poly in entries}
        for left in entries:
            for right in entries | scaled:
                for sign in (-1, 1):
                    total = add(left, right, sign)
                    if not total:
                        continue
                    match = unsigned(primitive_at_zero(total))
                    if ((right in entries and match in scaled)
                            or (right in scaled and match in entries)):
                        return coefficient
    return None


def divide(left, right):
    remainder = list(map(Fraction, left))
    quotient = [0] * max(0, len(left) - len(right) + 1)
    for i in range(len(quotient) - 1, -1, -1):
        coefficient = remainder[i + len(right) - 1] / right[-1]
        quotient[i] = coefficient
        for j, value in enumerate(right):
            remainder[i + j] -= coefficient * value
    return polynomial(quotient), polynomial(remainder)


def exact_quotient(left, right):
    quotient, remainder = divide(left, right)
    assert not remainder
    return quotient


def monic(poly):
    return tuple(Fraction(c) / poly[-1] for c in poly)


def polynomial_gcd(left, right):
    while right:
        _, remainder = divide(left, right)
        left, right = right, remainder
    return monic(left)


def squarefree_support(poly):
    derivative = tuple(i * poly[i] for i in range(1, len(poly)))
    return exact_quotient(poly, polynomial_gcd(poly, derivative))


def valuation_blocks(polynomials):
    polynomials = tuple(monic(primitive_at_zero(poly)) for poly in polynomials)
    support = ONE
    for poly in polynomials:
        distinct = squarefree_support(poly)
        support = multiply(support, exact_quotient(distinct, polynomial_gcd(support, distinct)))
    factors = [(support, ())]
    for poly in polynomials:
        following = []
        for factor, signature in factors:
            remaining = poly
            valuation = 0
            while len(factor) > 1:
                common = polynomial_gcd(factor, remaining)
                if common != factor:
                    following.append((exact_quotient(factor, common), (*signature, valuation)))
                factor = common
                remaining = exact_quotient(remaining, common)
                valuation += 1
        factors = following
    return factors


def reduce_signature(vector, basis):
    for pivot, row in basis.items():
        if pivot in vector:
            vector = subtract_signature(vector, row, vector[pivot])
    return vector


def span(vectors):
    basis = {}
    for vector in vectors:
        vector = reduce_signature(vector, basis)
        if vector:
            pivot = min(vector)
            basis[pivot] = {key: value * vector[pivot] % 3 for key, value in vector.items()}
    return basis


def branch_data(kernel):
    vectors = []
    branch_values = 0
    for factor, signature in valuation_blocks(kernel):
        first, *others = signature
        vector = {i: (value - first) % 3 for i, value in enumerate(others) if (value - first) % 3}
        if vector:
            vectors.append(vector)
            branch_values += len(factor) - 1
    rank = len(span(vectors))
    return rank, branch_values, 1 + 3**rank * (branch_values - 1)


def in_cube_span(kernel, numerator, denominator):
    polynomials = (*kernel, numerator, denominator)
    valuations = [signature for _, signature in valuation_blocks(polynomials)]
    leading = [factor_int(poly[-1]) for poly in polynomials]
    valuations.extend(tuple(entry.get(prime, 0) for entry in leading)
                      for prime in set().union(*leading))
    classes = [{i: row[j] % 3 for i, row in enumerate(valuations) if row[j] % 3}
               for j in range(len(polynomials))]
    first, *generators, numerator, denominator = classes
    basis = span(subtract_signature(column, first) for column in generators)
    return not reduce_signature(subtract_signature(numerator, denominator), basis)


def cyclotomic_obstruction(kernel, positions):
    # T and each ratio of cell values must be rational cubes at a solution.
    if any(in_cube_span(kernel, (1, sign, 1), ONE) for sign in (-1, 1)):
        return True
    entries = tuple(multiply(kernel[column], weight) for column, weight in positions)
    for left, right in combinations(entries, 2):
        left2 = multiply(left, left)
        right2 = multiply(right, right)
        mixed = multiply(left, right)
        for sign in (-1, 1):
            numerator = add(add(left2, right2), mixed, sign)
            if in_cube_span(kernel, numerator, right2):
                return True
    return False


def main():
    counts = Counter()
    genera = Counter()
    for singleton in range(9):
        for pairs in patterns(tuple(cell for cell in range(9) if cell != singleton)):
            rows, positions = system(pairs, singleton)
            reason, kernel = candidate(rows, positions)
            if reason == "survivor":
                if cyclotomic_obstruction(kernel, positions):
                    reason = "cyclotomic_obstruction"
                else:
                    genera[branch_data(kernel)] += 1
            counts[reason] += 1
    for reason, count in sorted(counts.items()):
        print(reason, count)
    for data, count in sorted(genera.items(), key=lambda entry: entry[0][-1]):
        print("rank, branch values (in T), genus", data, count)


if __name__ == "__main__":
    main()
