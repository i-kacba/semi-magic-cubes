"""Mordell--Weil sieve for the (4921,1,1) cover of the fixed-gap example."""

from functools import cache
from itertools import product
from math import gcd, isqrt, lcm, prod

from modular_sieve import add
from rank_one_sieve import P, Q, cyclic_subgroup, root_ratios, scale
from rank_two_sieve import allowed, finite_points


K = 4921
COEFFICIENTS = (K, 1, 1)
BASIS = ((-703, -6327), (-136, -19620), (777, 29267), (0, 4 * K))


def sum_points(points, p):
    total = None
    for point in points:
        total = add(total, point, p)
    return total


def good_primes(limit):
    for p in range(5, limit):
        if (6 * K) % p and all(p % d for d in range(2, isqrt(p) + 1)):
            yield p


def saturation(groups, reductions):
    certified = {}
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        relations = [(*coefficients, t) for coefficients in product(range(q), repeat=3)
                     if next((c for c in coefficients if c), 0) == 1
                     for t in range(3 if q == 3 else 1)]
        for p, group in groups.items():
            if len(group) % q:
                continue
            multiples = {scale(point, q, p) for point in group}
            basis_tables = [tuple(scale(Pt, n, p) for n in range(q)) for Pt in reductions[p]]
            relations = [row for row in relations
                         if sum_points((table[n] for table, n in zip(basis_tables, row)), p) in multiples]
            if not relations:
                certified[q] = p
                break
    return certified


def sieve(groups, reductions, index_primes):
    primes = []
    for p, group in groups.items():
        if P * Q * (Q - P) % p == 0:
            continue
        order = len(group)
        for q in index_primes:
            while order % q == 0:
                order //= q
        if order != 1:
            continue
        *basis, torsion = reductions[p]
        subgroups = [cyclic_subgroup(point, p) for point in basis]
        periods = tuple(map(len, subgroups))
        primes.append((lcm(*periods), p, periods, subgroups, torsion))
    moduli, possible = (1, 1, 1), [(0, 0, 0, t) for t in range(3)]
    for _, p, periods, subgroups, torsion in sorted(primes):
        new_moduli = tuple(lcm(old, period) for old, period in zip(moduli, periods))
        expansion = prod(new // old for old, new in zip(moduli, new_moduli))
        if len(possible) * expansion > 1_500_000:
            continue
        ratios, cubes = root_ratios(p)
        torsion_points = [scale(torsion, t, p) for t in range(3)]

        @cache
        def admissible(i, j, k, t):
            point = sum_points((subgroups[0][i], subgroups[1][j], subgroups[2][k], torsion_points[t]), p)
            return allowed(point, K, COEFFICIENTS, p, ratios, cubes)

        shifts = list(product(*(range(0, new, old) for old, new in zip(moduli, new_moduli))))
        next_possible = []
        for i, j, k, t in possible:
            for u, v, w in shifts:
                row = (i + u, j + v, k + w)
                if admissible(*(n % period for n, period in zip(row, periods)), t):
                    next_possible.append((*row, t))
        moduli, possible = new_moduli, next_possible
        print(p, "moduli", *moduli, "survivors", len(possible), flush=True)
        if not possible:
            break
    if 0 < len(possible) <= 10:
        print("final residue classes", sorted(possible))
    return len(possible)


def main():
    assert all(y*y == x*x*x + 16*K*K for x,y in BASIS)
    groups = {p: finite_points(K, p) for p in good_primes(1500)}
    assert gcd(*(len(group) for group in groups.values())) == 3
    reductions = {p: tuple((x % p, y % p) for x,y in BASIS) for p in groups}
    certified = saturation(groups, reductions)
    assert 2 in certified
    print("index prime exclusions", certified, flush=True)
    print("final survivors", sieve(groups, reductions, certified))


if __name__ == "__main__":
    main()
