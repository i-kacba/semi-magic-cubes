"""Formal-group congruences for hypothetical affine lifts of the last residue class."""

from fractions import Fraction
from math import gcd, isqrt

import numpy as np

from large_cover_saturation import BASIS, insert_row, quotient
from large_cover_sieve import K, P, Q, finite_points, reduce
from large_cover_tail import forced_denominators
from modular_sieve import add
from rank_one_sieve import cyclic_subgroup


MODULUS = 7560


def certify_index(targets, limit=60000):
    primes = bytearray([1]) * (limit + 1)
    primes[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if primes[p]:
            primes[p*p:limit+1:p] = b"\0" * ((limit-p*p)//p + 1)
    ranks = {q: {} for q in targets}
    witnesses = {}
    for p in range(5, limit + 1):
        if not primes[p] or 6*K % p == 0:
            continue
        if p % 3 == 2:
            count = p + 1
        else:
            x = np.arange(p, dtype=np.int64)
            squares = np.zeros(p, dtype=bool)
            squares[x*x % p] = True
            values = (x**3 + 16*K*K % p) % p
            count = 1 + 2*np.count_nonzero(squares[values]) - np.count_nonzero(values == 0)
        selected = [q for q in ranks if count % q == 0]
        if not selected:
            continue
        group = finite_points(K, p)
        assert len(group) == count
        for q in selected:
            digits = quotient(group, q, p)
            rows = ranks[q]
            for row in zip(*(digits[reduce(point, p)] for point in BASIS)):
                insert_row(rows, row, q)
            if len(rows) == len(BASIS):
                witnesses[q] = p
                del ranks[q]
        if not ranks:
            break
    return witnesses


def kernel_parameter(point, p):
    """Return order of reduction and t=-x/y of [order]P modulo p^4."""
    assert all(gcd(value.denominator, p) == 1 for value in point)
    order = len(cyclic_subgroup(reduce(point, p), p))
    assert order >= 2
    m = p**4
    x, y = reduce(point, m)
    if order == 2:
        s, a = 4*x*y*y, 3*x*x
        X = (a*a - 2*s) % m
        Y = (a*(s-X) - 8*y**4) % m
        Z = 2*y % m
    else:
        previous = add((x,y), (x,y), m)
        for _ in range(2, order - 1):
            previous = add(previous, (x,y), m)
        U, V = previous
        h, r = (x-U) % m, (y-V) % m
        X = (r*r-h**3-2*U*h*h) % m
        Y = (r*(U*h*h-X)-V*h**3) % m
        Z = h
    assert Y*Y % m == (X**3 + 16*K*K*Z**6) % m
    assert Z % p == 0 and gcd(Y, p) == 1
    return order, (-X*Z*pow(Y,-1,m)) % m


def main():
    primes = tuple(forced_denominators(MODULUS))
    certificates = certify_index(primes)
    print("index exclusions", certificates, flush=True)
    x, y = BASIS[0]
    kappa = -24*K*x*x/(y+4*K)**2
    eta = -Fraction(Q*(Q-P), 3*P)
    for p in primes:
        if p not in certificates:
            continue
        values = [kernel_parameter(point,p) for point in BASIS]
        assert all(MODULUS % order == 0 and t % p == 0 for order,t in values)
        row = [(MODULUS//order * (t//p)) % p**3 for order,t in values]
        ratio = eta / kappa
        cube_multiplier = ratio.numerator * pow(ratio.denominator, -1, p) % p
        print("prime", p, "modulus", p**3, "coefficients", row, "cube multiplier", cube_multiplier,
              "primitive", any(a % p for a in row))


if __name__ == "__main__":
    main()
