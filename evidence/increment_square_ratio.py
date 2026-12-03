"""Complete all rectangles with two bounded root increments of square ratio."""

import argparse
from collections import Counter
from math import gcd, isqrt

from sympy import divisors

from bounded_denominators import positive_pairs
from complete import cube_root_floor


def rectangles(limit, checked_gap):
    for s in range(2, isqrt(limit) + 1):
        for r in range(1, s):
            if gcd(r, s) != 1:
                continue
            for d in range(1, limit // (s * s) + 1):
                h, k = d * r * r, d * s * s
                # The mixed root difference k-h is divisible by six.
                if (k - h) % 6:
                    continue
                n, rem = divmod(d * d * (s**6 - r**6), 3)
                if rem or 3*d*(n+1)**2 + 4*h**3 <= 16*checked_gap:
                    continue
                for low in divisors(n):
                    if low * low >= n:
                        break
                    high = n // low
                    first, rem1 = divmod(high + low, 2*r)
                    second, rem2 = divmod(high - low, 2*s)
                    if rem1 or rem2 or first <= h or second <= k:
                        continue
                    x, parity1 = divmod(first - h, 2)
                    y, parity2 = divmod(second - k, 2)
                    if parity1 or parity2:
                        continue
                    gap = (x + h)**3 - x**3
                    assert gap == (y + k)**3 - y**3 and x > y > 0
                    if gap > checked_gap:
                        yield gap, y**3, x**3


def other_starts(gap, first, second):
    starts = {low for low, high in positive_pairs(gap)}
    assert {first, second} <= starts
    return starts - {first, second}


def complete(limit, checked_gap):
    counts = Counter()
    largest = 0
    for gap, base, next_base in rectangles(limit, checked_gap):
        counts['rectangles'] += 1
        largest = max(largest, gap)
        extra_rows = other_starts(gap, base, next_base)
        if not extra_rows:
            continue
        counts['has_third_row'] += 1
        other_gap = next_base - base
        extra_columns = other_starts(other_gap, base, base + gap)
        if extra_columns:
            counts['both_extensions'] += 1
        for row in extra_rows:
            for col in extra_columns:
                last = row + col - base
                grid = ((base, base + gap, col), (next_base, next_base + gap, col + other_gap),
                        (row, row + gap, last))
                if last <= 0 or len(set().union(*grid)) != 9:
                    continue
                counts['positive_distinct_candidates'] += 1
                root = cube_root_floor(last)
                print(f'gap {gap}, last cell {last}, floor cube root {root}')
                if root**3 == last:
                    raise SystemExit(f'WITNESS in additive coordinates: {grid}')
    print(f'max increment {limit}, excluding previously checked gaps through {checked_gap}')
    for key in ('rectangles', 'has_third_row', 'both_extensions', 'positive_distinct_candidates'):
        print(key, counts[key])
    print(f'largest candidate gap {largest}, no witness')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int)
    parser.add_argument('--checked-gap', type=int, default=10**13)
    args = parser.parse_args()
    complete(args.limit, args.checked_gap)
