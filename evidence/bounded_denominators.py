"""Check fixed gaps with at most two split primes, or three for separated rows."""

from itertools import combinations
from math import gcd, isqrt

from complete import cube_pairs, cube_root_floor
from elliptic import certify_prime, factor


def split_powers(limit):
    yield 1, 1
    for prime in range(7, limit + 1, 3):
        if any(prime % divisor == 0 for divisor in range(2, isqrt(prime) + 1)):
            continue
        power = prime
        while power <= limit:
            yield power, prime
            power *= prime


def inert_parts(span):
    limit = 3 * (cube_root_floor(span) + 1) // 2
    for inert in range(1, isqrt(limit) + 1):
        if all(prime % 3 != 1 for prime in factor(inert)):
            yield inert, 3 if inert % 3 == 0 else 1


def denominators(span):
    # With W=I*A*B and A>=B, the spacing bound implies I^2*A < 3*cuberoot(span)/2.
    limit = 3 * (cube_root_floor(span) + 1) // 2
    powers = sorted(split_powers(limit))
    for inert, loss in inert_parts(span):
        for index, (large, prime) in enumerate(powers):
            if inert**2 * large > limit:
                break
            spacing_count = 8 if large == 1 else 2
            for small, other_prime in powers[:index+1]:
                if small != 1 and other_prime == prime:
                    continue
                if spacing_count**3 * inert**6 * large**6 < loss**3 * small**3 * span:
                    yield inert * large * small


def three_split_denominators(span):
    for inert, loss in inert_parts(span):
        if 8 * inert**6 >= loss**3 * span:
            continue
        limit = cube_root_floor(3 * loss**2 * span // (2 * inert**3))
        powers = sorted((power, prime) for power, prime in split_powers(limit) if prime != 1)
        for (a, p), (b, q), (c, r) in combinations(powers, 3):
            if len({p, q, r}) != 3:
                continue
            denominator = inert * a * b * c
            if denominator**3 >= 27 * loss**3 * span**2:
                continue
            if (2 * inert**3 * c**3)**3 < (loss * denominator)**3 * span:
                yield denominator


def positive_pairs(gap):
    divisors = {1}
    for prime in factor(gap):
        certify_prime(prime)
        divisors |= {divisor * prime for divisor in divisors}
    max_step = cube_root_floor(gap - 1)
    return cube_pairs(gap, (step for step in divisors if step <= max_step))


def check_shape(horizontal, vertical):
    offsets = sorted(a + b for a in (0, vertical[0], sum(vertical))
                     for b in (0, horizontal[0], sum(horizontal)))
    assert len(set(offsets)) == 9
    span = offsets[-1]
    two_split = sorted(denominators(span))
    separated = min(vertical) > sum(horizontal) or min(horizontal) > sum(vertical)
    three_split = sorted(three_split_denominators(span)) if separated else []
    possible = two_split + three_split
    assert len(set(possible)) == len(possible)
    pair_count = 0
    witnesses = []
    for denominator in possible:
        scale = denominator**3
        for start, _ in positive_pairs(scale * min(horizontal[0], vertical[0])):
            pair_count += 1
            roots = []
            for offset in offsets:
                value = start + scale * offset
                root = cube_root_floor(value)
                if root**3 != value:
                    break
                roots.append(root)
            else:
                if gcd(denominator, *roots) == 1:
                    witnesses.append((denominator, roots))
    print(f'cube span {span}, up to two split primes {len(two_split)}, '
          f'exactly three split primes {len(three_split)}, maximum {max(possible, default=0)}, '
          f'positive pairs {pair_count}, witnesses {witnesses}')


if __name__ == '__main__':
    check_shape((72**3-51**3, 115**3-72**3), (165**3-72**3, 618**3-165**3))
