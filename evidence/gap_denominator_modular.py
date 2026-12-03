"""Force primes into a rational root denominator by testing fixed gap offsets."""

from math import isqrt, prod


def forced_split_primes(offsets, limit):
    for prime in range(7, limit, 3):
        if any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
            continue
        cubes = {pow(root, 3, prime) for root in range(prime)}
        bases = cubes.copy()
        for offset in offsets:
            bases.intersection_update((cube - offset) % prime for cube in cubes)
            if not bases:
                yield prime
                break


if __name__ == '__main__':
    horizontal = (0, 240597, 1388224)
    vertical = (0, 4118877, 235655784)
    offsets = sorted(row + column for row in vertical for column in horizontal)
    bound = 2000
    forced = list(forced_split_primes(offsets, bound))
    modulus = prod(forced)
    print(f'offsets {offsets}')
    print(f'forced split primes below {bound}: {len(forced)}')
    print(forced)
    print(f'forced divisor has {len(str(modulus))} digits: {modulus}')
