"""Reduce the 60 certified coefficient classes using seven more good primes."""

from ast import literal_eval
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from pathlib import Path

import numpy as np

from complete import cube_root_floor
from large_cover_saturation import BASIS
from large_cover_sieve import (COEFFICIENTS, K, P, Q, apply_conditions, exponent, finite_points,
                               local_data, projected_conditions)


EXTRA_PRIMES = (1511, 1619, 1657, 1801, 2011, 2099, 2267)


def forced_denominators(modulus):
    for prime in range(5, 480):
        if (6*K*P*Q*(Q-P)) % prime == 0 or any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
            continue
        if modulus % exponent(finite_points(K, prime), prime):
            continue
        roots = defaultdict(list)
        for x in range(prime):
            roots[x**3 % prime].append(x)
        ratio = Q * pow(P, -1, prime) % prime
        finite = any((z-x-ratio*(y-x)) % prime == 0 for x in range(prime)
                     for y in roots[(x**3+P) % prime] for z in roots[(x**3+Q) % prime])
        other_infinity = any(y != 1 and (z-1-ratio*(y-1)) % prime == 0
                             for y, z in product(roots[1], repeat=2))
        if not finite and not other_infinity:
            yield prime


def main():
    path = Path(__file__).with_name("large-cover-joined-classes.log")
    data = path.read_text().splitlines()
    count = next(line for line in data if line.startswith("final modulus and survivors "))
    modulus, expected = literal_eval(count.removeprefix("final modulus and survivors "))
    row_text = next(line for line in data if line.startswith("final classes "))
    rows = np.array(literal_eval(row_text.removeprefix("final classes ")), dtype=np.int32)
    assert modulus == 7560 and len(rows) == expected == 60

    a, b, c = COEFFICIENTS
    scale = cube_root_floor(a*b*c // K)
    assert a*b*c == scale**3*K
    x, v = Fraction(a*a*b,8*scale**3), Fraction(-a*b,4*scale**2)
    assert (4*v,4*(2*x-K)) == BASIS[0]
    assert K / x == Fraction(Q,P)
    boundary = [1,0,0,0,0,0]

    for prime in EXTRA_PRIMES:
        assert (6*K*P*Q*(Q-P)) % prime
        local = local_data({prime: finite_points(K, prime)})
        rows = apply_conditions(rows, projected_conditions(local, modulus))
        assert boundary in rows.tolist()
        print("prime",prime,"classes",len(rows))
    print("final modulus",modulus,"classes",rows.tolist())
    assert rows.tolist() == [boundary]
    primes = tuple(forced_denominators(modulus))
    print("forced denominator primes", primes, "product", prod(primes))


if __name__ == "__main__":
    main()
