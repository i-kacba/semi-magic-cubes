#!/usr/bin/env python3
"""Use two independently chosen new rows to define the moving column gap."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessFixedDiagonalGapRatio import MODULI, CUBES
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import WORDS, arm
from WitnessRationalSupport import witness


def first_failure(value):
    return next((p for p in MODULI if value.numerator % p not in CUBES[p] or
                 value.denominator % p not in CUBES[p]), None)


def evaluate(first, second, hole, column, counts):
    r, s = first
    g, h = second
    k, l = hole
    v, w = column
    forced = v**3 + k**3 - r**3
    present = (r, s, v, k, l, g, h, w)
    if min(*present, forced) <= 0 or len(set(present)) != 8 or forced in {x**3 for x in present}:
        counts["inadmissible_column"] += 1
        return None
    counts["positive_eight"] += 1
    roots = ((r, s, v), (k, l, None), (g, h, w))
    values = square(tuple(tuple(forced if x is None else x**3 for x in row) for row in roots))
    sums = [sum(row) for row in (*values, *zip(*values))]
    assert len(set(sums)) == 1
    failure = first_failure(forced)
    counts["exact_tests"] += 1
    z = cube_root(forced)
    if z is not None:
        witness(square(((r, s, v), (k, l, z), (g, h, w))))
    if failure is not None:
        counts[f"fail_{failure}"] += 1
    prefix = len(MODULI) if failure is None else MODULI.index(failure)
    return prefix, dict(failure=failure, roots=[[None if x is None else str(x) for x in row]
                                                    for row in roots],
                        ninth=str(forced), common_sum=str(sums[0]))


def scan(anchors):
    total = Counter()
    best = None
    for seed, item in enumerate(anchors):
        a, b, d, e = map(Q, item["roots"])
        assert min(a, b, d, e) > 0 and len({a, b, d, e}) == 4 and a**3 + e**3 == b**3 + d**3
        counts = Counter()
        for axis, marks in enumerate((((a, b), (d, e)), ((a, d), (b, e)))):
            rows = [arm(*marks, word) for word in WORDS]
            for i, j in combinations(range(len(WORDS)), 2):
                counts["labels"] += 2 * len(WORDS)
                first, second = rows[i], rows[j]
                if first is None or second is None or min(*first, *second) <= 0 or len({*first, *second}) != 4:
                    counts["inadmissible_row_pair"] += 2 * len(WORDS)
                    continue
                r, s = first
                g, h = second
                for n, word in enumerate(WORDS):
                    column = arm((r, g), (s, h), word)
                    if column is None:
                        counts["column_pole"] += 2
                        continue
                    tests = [evaluate(first, second, hole, column, counts) for hole in marks]
                    if any(test is None for test in tests):
                        continue
                    left, right = tests
                    prefixes = (left[0], right[0])
                    score = (max(prefixes), abs(left[0] - right[0]))
                    if score[1] and (best is None or score > best[0]):
                        best = score, dict(seed=seed, axis=axis, row_indices=(i, j), column_index=n,
                                           prefixes=prefixes, controls=(left[1], right[1]))
        assert counts["labels"] == 2 * 66 * 12 * 2
        assert counts["labels"] == sum(counts[k] for k in (
            "inadmissible_row_pair", "column_pole", "inadmissible_column", "positive_eight"))
        print(json.dumps(dict(seed=seed, **item, counts=counts), sort_keys=True), flush=True)
        total.update(counts)
    print(json.dumps(dict(total=total), sort_keys=True), flush=True)
    if best is not None:
        print(json.dumps(dict(matched_hole_control=best[1]), sort_keys=True), flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    scan(json.loads(Path("WitnessTwoMovingRows.anchors.json").read_text())["anchors"])
