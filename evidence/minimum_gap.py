"""Exclude gaps up to a given bound without a root cutoff for the completion."""

from itertools import combinations
from math import isqrt
import sys

import numpy as np

from bounded_denominators import positive_pairs
from complete import cube_root_floor


GAP_LIMIT = 10**12


def gaps_with_three_pairs(limit):
    # (x+h)^3-x^3 <= limit iff 3(2x+h)^2 <= 4 floor(limit/h)-h^2.
    steps = range(1, cube_root_floor(limit - 1) + 1)
    lengths = [(isqrt((4 * (limit // h) - h*h) // 3) - h) // 2 for h in steps]
    gaps = np.empty(sum(lengths), dtype=np.int64)
    start = 0
    for h, length in zip(steps, lengths):
        end = start + length
        x = np.arange(1, length + 1, dtype=np.int64)
        gaps[start:end] = h * (3*x*x + 3*x*h + h*h)
        start = end
    assert start == gaps.size
    gaps.sort()
    repeated = np.unique(gaps[:-2][gaps[:-2] == gaps[2:]])
    return start, repeated


def is_positive_cube(value):
    return value > 0 and cube_root_floor(value)**3 == value


def possible_columns(small, large):
    # Use the smaller adjacent gap to limit the root-step search range.
    if small <= large - small:
        for low, middle in positive_pairs(small):
            high = low + large
            if is_positive_cube(high):
                yield low, middle, high
    else:
        for middle, high in positive_pairs(large - small):
            low = high - large
            if is_positive_cube(low):
                yield low, middle, high


def main(limit=GAP_LIMIT):
    pair_count, gaps = gaps_with_three_pairs(limit)
    print(f"gap limit {limit}, positive pairs {pair_count}, "
          f"gaps with three pairs {len(gaps)}", flush=True)
    checks = 0
    for gap in map(int, gaps):
        pairs = sorted(positive_pairs(gap))
        assert len(pairs) >= 3
        for rows in combinations(pairs, 3):
            used = {value for row in rows for value in row}
            if len(used) < 6:
                continue
            checks += 1
            small = rows[1][0] - rows[0][0]
            large = rows[2][0] - rows[0][0]
            known = set(zip(*rows))
            columns = set(possible_columns(small, large))
            assert known <= columns
            for column in columns:
                if used.isdisjoint(column):
                    raise SystemExit(f"WITNESS: columns {sorted(known | {column})}")
    print(f"completion checks {checks}, no witness")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else GAP_LIMIT)
