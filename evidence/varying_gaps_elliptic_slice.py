"""Sieve the genus-190 repeated-ratio family through Cremona curve 243a1."""

import argparse
from fractions import Fraction
from math import gcd, isqrt

from modular_sieve import add


# y^2 + y = x^3 - 1, (x,y) = (X/4,(Y-4)/8).
# Cremona 243a1 has generator (1,0) and trivial rational torsion.
GENERATOR = (4, 4)


def grid(ratio):
    first = ratio**3 - ratio**2 + 1
    second = ratio**3 - ratio + 1
    middle = ratio**3 - ratio**2 + ratio
    return ((1, ratio, ratio * first),
            (first, middle, ratio * second),
            (second, ratio**3, ratio**4))


def local_condition(prime):
    point = (GENERATOR[0] % prime, GENERATOR[1] % prime)
    cubes = {pow(root, 3, prime) for root in range(prime)}
    inverse = pow(8, -1, prime)
    allowed = {0}
    for n in range(1, prime + 2 * isqrt(prime) + 3):
        if point is None:
            assert {1 % n, -1 % n} <= allowed
            return n, allowed
        x, y = point
        assert (y*y - x**3 + 48) % prime == 0
        ratio = (y + 4) * inverse % prime
        entries = grid(ratio)
        if all(value % prime in cubes for value in
               (ratio, entries[1][0], entries[2][0], entries[1][1])):
            allowed.add(n)
        point = add(point, GENERATOR, prime)
    raise AssertionError("The subgroup did not close within the Hasse bound")


def intersect(residues, modulus, allowed, order, bound):
    if modulus > 2 * bound:
        return {n for n in residues if n % order in allowed}, modulus

    common = gcd(modulus, order)
    quotient = order // common
    period = modulus * quotient
    inverse = pow(modulus // common, -1, quotient)
    following = set()
    for residue in residues:
        for local_residue in allowed:
            difference = local_residue - residue
            if difference % common:
                continue
            shift = (difference // common) * inverse % quotient
            candidate = (residue + modulus * shift) % period
            if 2 * candidate > period:
                candidate -= period
            if abs(candidate) <= bound:
                following.add(candidate)
    return following, period


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", default=10**16, type=int)
    parser.add_argument("--prime-limit", default=600, type=int)
    args = parser.parse_args()
    assert args.index >= 1
    control = grid(8)
    assert len({v for row in control for v in row}) == 9
    assert all(control[i][j] == control[i][0] + control[0][j] - 1
               for i in range(3) for j in range(3))
    assert add(tuple(map(Fraction, GENERATOR)), tuple(map(Fraction, GENERATOR))) == (28, -148)

    conditions = []
    for prime in range(7, args.prime_limit, 6):
        if any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
            continue
        order, allowed = local_condition(prime)
        conditions.append((Fraction(len(allowed), order), prime, order, allowed))
    candidates, modulus = {0}, 1
    for _, prime, order, allowed in sorted(conditions):
        following, period = intersect(candidates, modulus, allowed, order, args.index)
        if period != modulus or following != candidates:
            print(f"prime={prime} order={order} period={period} residues={len(following)}")
        candidates, modulus = following, period
        if modulus > 2 * args.index and candidates == {-1, 0, 1}:
            break
    form = "coefficients" if modulus > 2 * args.index else "residue classes"
    print(f"|n| <= {args.index} primes < {args.prime_limit} {form}={len(candidates)}")
    if len(candidates) <= 30:
        print(sorted(candidates))


if __name__ == "__main__":
    main()
