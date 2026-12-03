"""Complete candidate gap pairs without a bound on the cubic roots."""

from itertools import combinations
from math import isqrt
import sys


def cube_root_floor(n):
    lower, upper = 0, 1 << ((n.bit_length() + 2) // 3)
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if middle**3 <= n:
            lower = middle
        else:
            upper = middle
    return lower


def cube_pairs(gap, deltas=None):
    if deltas is None:
        deltas = range(1, cube_root_floor(gap - 1) + 1)
    for delta in deltas:
        quotient, residue = divmod(gap, delta)
        if residue:
            continue
        square, residue = divmod(4 * quotient - delta**2, 3)
        if residue:
            continue
        twice_root_plus_delta = isqrt(square)
        if twice_root_plus_delta**2 != square:
            continue
        root, residue = divmod(twice_root_plus_delta - delta, 2)
        if residue or root <= 0:
            continue
        start = root**3
        yield start, start + gap


def triples(small, large, deltas=None):
    for start, middle in cube_pairs(small, deltas):
        end = start + large
        if cube_root_floor(end)**3 == end:
            yield start, middle, end


def main():
    count = 0
    max_completions = 0
    for line in sys.stdin:
        small, large = map(int, line.split())
        candidates = list(triples(small, large))
        if len(candidates) < 2:
            raise ValueError(f"gap pair has fewer than two seed triples: {small} {large}")
        count += 1
        max_completions = max(max_completions, len(candidates))
        for three in combinations(candidates, 3):
            if len({value for triple in three for value in triple}) == 9:
                print(f"witness translated cubes: {three}")
                return
    print(f"gap_pairs={count} max_global_triples={max_completions} no_witness")


if __name__ == "__main__":
    main()
