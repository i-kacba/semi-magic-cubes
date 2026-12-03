"""Mordell--Weil sieve for diagonal covers whose elliptic rank is at most two."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm, prod

from modular_sieve import add
from rank_one_sieve import P, Q, cyclic_subgroup, root_ratios, scale


CASES = {
    1406: ((37, 1, 38), ((-148, 5328), ('-588596/2025', '242335792/91125'))),
    3926: ((1, 151, 26), ((-520, 10296), ('7420/9', '-767008/27'))),
    851942: ((31, 151, 182), ((-18724, -2246880), (1015560, -1023436232))),
}


def reduce(point, p):
    if any(v.denominator % p == 0 for v in point):
        return None
    return tuple(v.numerator * pow(v.denominator, -1, p) % p for v in point)


def good_primes(k):
    for p in range(5, 700):
        if (6 * k) % p and all(p % d for d in range(2, isqrt(p) + 1)):
            yield p


def finite_points(k, p):
    roots = defaultdict(list)
    for y in range(p):
        roots[y * y % p].append(y)
    return [None] + [(x, y) for x in range(p) for y in roots[(x**3 + 16 * k * k) % p]]


def saturation(groups, reductions):
    certified = {}
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        relations = list(product([(1, k) for k in range(q)] + [(0, 1)], range(3 if q == 3 else 1)))
        for p, group in groups.items():
            if len(group) % q:
                continue
            multiples = {scale(pt, q, p) for pt in group}
            A, B, T = reductions[p]
            relations = [((i, j), t) for (i, j), t in relations
                         if add(add(scale(A, i, p), scale(B, j, p), p), scale(T, t, p), p) in multiples]
            if not relations:
                certified[q] = p
                break
    return certified


def allowed(point, k, coefficients, p, ratios, cubes):
    if point is None:
        return 0 in ratios
    a, b, _ = coefficients
    _, wy = point
    x = (wy + 4 * k) * pow(8, -1, p) % p
    u = k * pow(x, -1, p) % p if x else None
    return (u in ratios
            and x * pow(a * a * b, -1, p) % p in cubes
            and (k - x) * pow(a * b * b, -1, p) % p in cubes)


def sieve(k, coefficients, groups, reductions, certified):
    primes = []
    for p, group in groups.items():
        if P * Q * (Q - P) % p == 0:
            continue
        order = len(group)
        for q in certified:
            while order % q == 0:
                order //= q
        if order != 1:
            continue
        A, B, T = reductions[p]
        first, second = cyclic_subgroup(A, p), cyclic_subgroup(B, p)
        primes.append((lcm(len(first), len(second)), p, first, second, T))
    M, N, possible = 1, 1, [(0, 0, t) for t in range(3)]
    for _, p, first, second, T in sorted(primes):
        r, s = len(first), len(second)
        next_M, next_N = lcm(M, r), lcm(N, s)
        if next_M * next_N > 2_000_000:
            continue
        ratios, cubes = root_ratios(p)
        shifts = [scale(T, t, p) for t in range(3)]
        good = set()
        for i, A in enumerate(first):
            for j, B in enumerate(second):
                base = add(A, B, p)
                for t, Tt in enumerate(shifts):
                    if allowed(add(base, Tt, p), k, coefficients, p, ratios, cubes):
                        good.add((i, j, t))
        possible = [(i + u, j + v, t) for i, j, t in possible
                    for u in range(0, next_M, M) for v in range(0, next_N, N)
                    if ((i + u) % r, (j + v) % s, t) in good]
        M, N = next_M, next_N
        if k == 851942:
            assert (1 % M, 0, 0) in possible
        print(p, "moduli", M, N, "survivors", len(possible), flush=True)
        if not possible:
            break
    if 0 < len(possible) <= 5:
        print("final residue classes", sorted(possible))
    return len(possible)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int, nargs='?', choices=CASES, default=1406)
    k = parser.parse_args().k
    coefficients, basis = CASES[k]
    assert prod(coefficients) == k
    groups = {p: finite_points(k, p) for p in good_primes(k)}
    assert gcd(*(len(group) for group in groups.values())) == 3
    points = tuple(tuple(map(Fraction, pt)) for pt in (*basis, (0, 4 * k)))
    assert all(y*y == x*x*x + 16*k*k for x,y in points)
    reductions = {p: tuple(reduce(pt, p) for pt in points) for p in groups}
    certified = saturation(groups, reductions)
    print("index prime exclusions", certified, flush=True)
    assert 2 in certified
    print("final survivors", sieve(k, coefficients, groups, reductions, certified))


if __name__ == "__main__":
    main()
