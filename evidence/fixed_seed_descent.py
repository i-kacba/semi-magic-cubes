"""Local restrictions on descent coefficients for the published eight-cube example."""

from collections import defaultdict
from itertools import product
from math import isqrt, prod


P, Q = 152551, 8727992
GAPS = (P, Q - P, Q)
FACTORS = (((7, 1), (19, 1), (31, 1), (37, 1)),
           ((7, 2), (19, 1), (61, 1), (151, 1)),
           ((2, 3), (7, 1), (13, 1), (19, 1), (631, 1)))
KNOWN = {(31, 151, 182), (7, 49, 7)}


def valuation_unit(n, prime):
    valuation = 0
    while n % prime == 0:
        valuation += 1
        n //= prime
    return valuation, n


def coeffs(factors):
    return [prod(values) for values in product(*((1, prime ** (e if e < 3 else 1)) for prime, e in factors))]


def ratio_classes(triple, modulus, representative):
    inverse = pow(triple[0], -1, modulus)
    return tuple(representative(value * inverse % modulus) for value in triple[1:])


def three_classes():
    def sign_class(r):
        return min(r, 9 - r)

    # W unit: normalize W=1 modulo 27. Cubes modulo 9 force X=0 modulo 3.
    # W nonunit: the unit-part ratios are the gap ratios modulo 9.
    y_values = [y for y in range(9) if pow(y, 3, 27) == P % 27]
    z_values = [z for z in range(9) if pow(z, 3, 27) == Q % 27]
    differences = [(y - x, z - y, z - x) for x, y, z in product((0, 3, 6), y_values, z_values)]
    allowed = {ratio_classes(row, 9, sign_class) for row in (*differences, GAPS)}
    return allowed, sign_class


def local_signatures(prime):
    roots = defaultdict(list)
    for x in range(prime):
        roots[pow(x, 3, prime)].append(x)
    finite = ((x, y, z) for x in range(prime)
              for y in roots[(pow(x, 3, prime) + P) % prime]
              for z in roots[(pow(x, 3, prime) + Q) % prime])
    infinite = ((1, y, z) for y, z in product(roots[1], repeat=2))
    exponents_units = tuple(valuation_unit(gap, prime) for gap in GAPS)

    def character(unit):
        return pow(unit, (prime - 1) // 3, prime)

    def signature(exponents, units):
        return exponents, ratio_classes(units, prime, character)

    def local_rows(rows):
        for x, y, z in rows:
            endpoint_pairs = ((x, y), (y, z), (x, z))
            if (0, 0) in endpoint_pairs:
                continue
            values = tuple(
                (exponent, gap_unit * pow(3 * u * u, -1, prime) % prime) if u == v else (0, (v - u) % prime)
                for (u, v), (exponent, gap_unit) in zip(endpoint_pairs, exponents_units)
            )
            exponents, units = tuple(zip(*values))
            yield signature(exponents, units)

    allowed = set(local_rows(finite)) | set(local_rows(infinite))

    def candidate_signature(triple):
        exponents, units = tuple(zip(*(valuation_unit(value, prime) for value in triple)))
        return signature(exponents, units)

    return allowed, candidate_signature


def main():
    assert tuple(prod(prime ** e for prime, e in factors) for factors in FACTORS) == GAPS
    candidates = set(product(*(coeffs(factors) for factors in FACTORS)))
    assert KNOWN <= candidates
    print("initial", len(candidates))
    allowed, representative = three_classes()
    candidates = {t for t in candidates if ratio_classes(t, 9, representative) in allowed}
    assert KNOWN <= candidates
    print("prime", 3, "cases", len(candidates), "allowed_ratio_classes", sorted(allowed))
    for prime in range(7, 1000, 6):
        if any(prime % n == 0 for n in range(2, isqrt(prime) + 1)):
            continue
        allowed, signature = local_signatures(prime)
        survivors = {t for t in candidates if signature(t) in allowed}
        assert KNOWN <= survivors
        if survivors != candidates:
            print("prime", prime, "cases", len(survivors))
        candidates = survivors
    print("final", len(candidates))
    for triple in sorted(candidates):
        print(triple, "known" if triple in KNOWN else "")


if __name__ == "__main__":
    main()
