"""Mordell--Weil sieve for two diagonal covers of Cremona curve 441b1."""

from collections import defaultdict
from itertools import product
from math import isqrt, lcm

from fixed_seed_descent import P, Q
from modular_sieve import add


GENERATOR = (-7, 21)
TORSION = (0, 28)


def scale(point, n, p):
    result = None
    while n:
        if n % 2:
            result = add(result, point, p)
        n //= 2
        if n:
            point = add(point, point, p)
    return result


def reduce(point, p):
    return tuple(x % p for x in point)


def cyclic_subgroup(point, p):
    result = [None]
    while (nxt := add(result[-1], point, p)) is not None:
        result.append(nxt)
    return result


def root_ratios(p):
    roots = defaultdict(list)
    for x in range(p):
        roots[pow(x, 3, p)].append(x)
    finite = ((x, y, z) for x in range(p)
              for y in roots[(x ** 3 + P) % p] for z in roots[(x ** 3 + Q) % p])
    infinity = ((1, y, z) for y, z in product(roots[1], repeat=2))
    ratios = set()
    for x, y, z in (*finite, *infinity):
        if y != x:
            ratios.add((z - x) * pow(y - x, -1, p) % p)
        elif z != x:
            ratios.add(None)
        else:
            ratios.add(Q * pow(P, -1, p) % p)
    return ratios, set(roots)


def allowed_point(point, a, b, p, ratios, cubes):
    if point is None:
        return 0 in ratios
    _, wy = point
    x = (wy + 28) * pow(8, -1, p) % p
    ratio = 7 * pow(x, -1, p) % p if x else None
    return (ratio in ratios
            and x * pow(a * a * b, -1, p) % p in cubes
            and (7 - x) * pow(a * b * b, -1, p) % p in cubes)


def sieve(a, b, primes, cap=65536):
    modulus, possible = 1, [{0} for _ in range(3)]
    known = (a, b) == (1, 7)
    for order, p, subgroup in primes:
        next_modulus = lcm(modulus, order)
        if next_modulus > cap:
            continue
        ratios, cubes = root_ratios(p)
        torsion = reduce(TORSION, p)
        for t in range(3):
            translate = scale(torsion, t, p)
            allowed = {m for m, point in enumerate(subgroup)
                       if allowed_point(add(point, translate, p), a, b, p, ratios, cubes)}
            possible[t] = {m + shift for m in possible[t] for shift in range(0, next_modulus, modulus)
                           if (m + shift) % order in allowed}
        modulus = next_modulus
        if known:
            assert (-1) % modulus in possible[0]
        if not any(possible):
            return modulus, possible, p
    return modulus, possible, None


def main():
    bad = 42 * P * Q * (Q - P)
    primes = []
    for p in range(5, 601):
        if bad % p == 0 or any(p % n == 0 for n in range(2, isqrt(p) + 1)):
            continue
        subgroup = cyclic_subgroup(reduce(GENERATOR, p), p)
        primes.append((len(subgroup), p, subgroup))
    for a, b in ((7, 1), (1, 7)):
        modulus, possible, stopped = sieve(a, b, sorted(primes))
        print((a, b, 1), "modulus", modulus, "survivors by torsion", [len(s) for s in possible], "empty at", stopped)
        if sum(map(len, possible)) <= 40:
            print([sorted(s) for s in possible])


if __name__ == "__main__":
    main()
