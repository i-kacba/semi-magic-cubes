"""Check every integral completion of the enumerated four-cube rectangles."""

import argparse
from collections import Counter
from math import isqrt
import sys

from bounded_denominators import positive_pairs
from complete import cube_root_floor


def other_starts(gap, first, second):
    # Same divisor-based completion as increment_square_ratio.py.
    starts = {low for low, _ in positive_pairs(gap)}
    assert {first, second} <= starts
    return starts - {first, second}


def quadratic_rectangles(limit, checked_gap):
    """Independent small-bound control using the discriminant in a."""
    for u in range(1, limit):
        for w in range(u + 1, limit + 1):
            for m in range(6, 3 * limit, 6):
                h, v = u + m, w + m
                discriminant = 3 * (12 * h * v * u * w - m**4)
                if discriminant < 0:
                    continue
                root = isqrt(discriminant)
                if root**2 != discriminant:
                    continue
                for signed_root in {root, -root}:
                    a, remainder = divmod(3 * (2 * u * w - m*m) + signed_root, 6 * m)
                    if not remainder and a > 0 and (a + h)**3 - a**3 > checked_gap:
                        yield a, a + h, a + v, a + u + w + m


def verify(rectangles, limit, checked_gap):
    counts = Counter()
    largest_gap = 0
    for a, b, c, d in rectangles:
        assert 0 < a < b < c < d and d - b <= limit
        base, right, below, far = (root**3 for root in (a, b, c, d))
        horizontal, vertical = right - base, below - base
        assert checked_gap < horizontal < vertical and far == base + horizontal + vertical
        counts['rectangles'] += 1
        largest_gap = max(largest_gap, horizontal)
        rows = other_starts(horizontal, base, below)
        if not rows:
            continue
        counts['has_third_row'] += 1
        columns = other_starts(vertical, base, right)
        if columns:
            counts['both_extensions'] += 1
        for row in sorted(rows):
            for column in sorted(columns):
                last = row + column - base
                grid = ((base, right, column), (below, far, column + vertical),
                        (row, row + horizontal, last))
                if last <= 0 or len(set().union(*grid)) != 9:
                    continue
                counts['positive_distinct_candidates'] += 1
                root = cube_root_floor(last)
                print(f'{a, b, c, d}: last cell {last}, floor cube root {root}', flush=True)
                if root**3 == last:
                    raise SystemExit(f'WITNESS in additive coordinates: {grid}')

    print(f'K {limit}, checked gap {checked_gap}')
    for key in ('rectangles', 'has_third_row', 'both_extensions', 'positive_distinct_candidates'):
        print(key, counts[key])
    print(f'largest smaller rectangle gap {largest_gap}, no witness')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int)
    parser.add_argument('--checked-gap', type=int, default=10**13)
    parser.add_argument('--control', action='store_true')
    args = parser.parse_args()
    rectangles = (tuple(map(int, line.split())) for line in sys.stdin)
    if args.control:
        observed = list(rectangles)
        expected = set(quadratic_rectangles(args.limit, args.checked_gap))
        assert len(observed) == len(expected) and set(observed) == expected
        print(f'independent quadratic control matched {len(observed)} rectangles')
        rectangles = observed
    verify(rectangles, args.limit, args.checked_gap)
