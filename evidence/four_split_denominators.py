"""Check the published gap shape with exactly four split denominator primes."""

from math import gcd

from bounded_denominators import positive_pairs, split_powers
from complete import cube_root_floor


def four_split_candidates(limit):
    # The other three distinct split primes contribute at least 7*13*19.
    primes = sorted({prime for _, prime in split_powers(limit // (7 * 13 * 19)) if prime != 1})
    counts = bytearray(limit + 1)
    for prime in primes:
        for denominator in range(prime, limit + 1, prime):
            counts[denominator] += 1

    for denominator, count in enumerate(counts):
        if count != 4:
            continue
        inert = denominator
        largest_power = 1
        for prime in primes:
            power = 1
            while inert % prime == 0:
                inert //= prime
                power *= prime
            largest_power = max(largest_power, power)
        yield denominator, inert, largest_power


def main():
    horizontal = (240597, 1147627)
    vertical = (4118877, 231536907)
    offsets = sorted(row + col for row in (0, vertical[0], sum(vertical))
                     for col in (0, horizontal[0], sum(horizontal)))
    span = offsets[-1]
    limit = cube_root_floor(729 * span**2 - 1)

    candidate_count = 0
    spacing_count = 0
    max_denominator = 0
    pair_count = 0
    full_grids = 0
    witnesses = []
    for denominator, inert, largest_power in four_split_candidates(limit):
        candidate_count += 1
        loss = 3 if denominator % 3 == 0 else 1
        if (2 * inert**3 * largest_power**3)**3 >= (loss * denominator)**3 * span:
            continue
        spacing_count += 1
        max_denominator = denominator

        scale = denominator**3
        for start, end in positive_pairs(scale * offsets[1]):
            pair_count += 1
            roots = [cube_root_floor(start), cube_root_floor(end)]
            for offset in offsets[2:]:
                value = start + scale * offset
                root = cube_root_floor(value)
                if root**3 != value:
                    break
                roots.append(root)
            else:
                full_grids += 1
                if gcd(denominator, *roots) == 1:
                    witnesses.append((denominator, roots))

    print(f"cube span {span}, denominator limit {limit}, exactly four split primes {candidate_count}")
    print(f"spacing survivors {spacing_count}, maximum surviving denominator {max_denominator}")
    print(f"positive pairs {pair_count}, full grids {full_grids}, witnesses {witnesses}")


if __name__ == "__main__":
    main()
