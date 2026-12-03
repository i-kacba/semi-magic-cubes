"""Search the large fixed-gap cover using exact CRT on the 3-descent equations."""

import argparse
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

from modular_sieve import add
from rank_one_sieve import scale
from rank_two_sieve import finite_points, reduce


K = 606653841157
PRIMES = (7, 13, 31, 37, 61, 151, 631)
ALPHA = ((1, 1, 1, 0, 1, 0, 0), (0, 2, 1, 2, 0, 1, 0), (0, 1, 2, 2, 0, 0, 1))
KNOWN = (
    (-73955119, -2341788843135),
    (901704440, -27185255196372),
    ("53301084265/36", "-12316793824279477/216"),
    ("201675609513/121", "-90626674971079261/1331"),
)


def coefficient_pairs():
    pairs = set()
    for weights in product(range(3), repeat=3):
        exponents = [sum(a * b for a, b in zip(weights, column)) % 3 for column in zip(*ALPHA)]
        d = prod(p**e for p, e in zip(PRIMES, exponents))
        e = prod(p**(-n % 3) for p, n in zip(PRIMES, exponents))
        pairs.add(tuple(sorted((d, e))))
    return sorted(pairs)


def ratios_mod_b(a, b, c):
    """A/C modulo squarefree b for a*A^3 + b*B^3 = c*C^3 with gcd(C,b)=1."""
    modulus, roots = 1, [0]
    for p in PRIMES:
        if b % p:
            continue
        target = c * pow(a, -1, p) % p
        choices = [j for j in range(1, p) if pow(j, 3, p) == target]
        inverse = pow(modulus, -1, p)
        roots = [r + modulus * ((j - r) * inverse % p) for r, j in product(roots, choices)]
        modulus *= p
    assert modulus == b
    return roots


def quotient_by_two(p):
    group = finite_points(K, p)
    classes = {scale(pt, 2, p): 0 for pt in group}
    flag = 1
    while len(classes) < len(group):
        representative = next(pt for pt in group if pt not in classes)
        classes.update({add(pt, representative, p): label | flag for pt, label in classes.items()})
        flag <<= 1
    return classes


def independence_test():
    primes = [p for p in range(5, 350) if (6 * K) % p and all(p % d for d in range(2, isqrt(p) + 1))]
    quotients = [(p, quotient_by_two(p)) for p in primes]
    rows = {}

    def insert(point):
        x, y = point
        assert y**2 == x**3 + 16 * K**2
        mask = sum(classes[reduce(point, p)] << (2 * i) for i, (p, classes) in enumerate(quotients))
        while mask and (top := mask.bit_length() - 1) in rows:
            mask ^= rows[top]
        if mask:
            rows[mask.bit_length() - 1] = mask
        return len(rows)

    return insert


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int, nargs="?", default=15000)
    bound = parser.parse_args().bound
    cubes = {n**3: n for n in range(-bound, bound + 1) if n}
    positive_cubes = [(n, n**3) for n in range(1, bound + 1)]
    insert = independence_test()
    for point in KNOWN:
        rank = insert(tuple(map(Fraction, point)))
    assert rank == 4
    found = set()
    tried = 0
    for d, e in coefficient_pairs():
        if d == e == 1:
            continue
        g = gcd(d, e, K)
        a, b, c = d // g, e // g, K // g
        roots = ratios_mod_b(a, b, c)
        print("class", d, e, "modulus", b, "ratio classes", len(roots), flush=True)
        for C, C3 in positive_cubes:
            if gcd(C, b) != 1:
                continue
            for r in roots:
                start = (r * C + bound) % b - bound
                for A in range(start, bound + 1, b):
                    if A == 0:
                        continue
                    tried += 1
                    B = cubes.get((c * C3 - a * A**3) // b)
                    if B is None or gcd(A, B, C) != 1:
                        continue
                    assert a * A**3 + b * B**3 == c * C3
                    x = Fraction(d * A**3, C3)
                    v = -g * Fraction(A * B, C**2)
                    point = 4 * v, 4 * (2 * x - K)
                    if point in found:
                        continue
                    found.add(point)
                    print("point", tuple(map(str, point)), (d, e), (A, B, C), flush=True)
                    rank = insert(point)
                    if rank == 5:
                        print("rank lower bound", rank, "CRT trials", tried, "bound", bound, flush=True)
                        return
    print("rank lower bound", rank, "CRT trials", tried, "bound", bound, "points", len(found))


if __name__ == "__main__":
    main()
