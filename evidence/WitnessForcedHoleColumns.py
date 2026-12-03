#!/usr/bin/env python3
"""Use the two possible R70 holes as exact marks on the column twists."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessMovingEdgeTwists import WORDS, arm
from WitnessTwoMovingRows import evaluate


def scan(anchors):
    grand_total = Counter()
    for seed, item in enumerate(anchors):
        a, b, d, e = map(Q, item["roots"])
        assert 0 < a < b < d < e and a**3 + e**3 == b**3 + d**3
        branches = [Counter() for _ in range(4)]
        for marks in (((a, b), (d, e)), ((a, d), (b, e))):
            rows = [arm(*marks, word) for word in WORDS]
            for first, second in combinations(rows, 2):
                admitted = (first is not None and second is not None
                            and min(*first, *second) > 0 and len({*first, *second}) == 4)
                for pivot, (base, remaining) in enumerate(((first, second), (second, first))):
                    for hole, original in enumerate(marks):
                        counts = branches[2*pivot + hole]
                        counts["labels"] += len(WORDS)
                        if not admitted:
                            counts["inadmissible_row_pair"] += len(WORDS)
                            continue
                        r, s = base
                        k, l = original
                        for word in WORDS:
                            column = arm((r, k), (s, l), word)
                            if column is None:
                                counts["column_pole"] += 1
                                continue
                            evaluate(base, original, remaining, column, counts)
        total = sum(branches, Counter())
        assert all(c["labels"] == 2*66*12 for c in branches)
        for counts in branches:
            assert counts["labels"] == sum(counts[k] for k in (
                "inadmissible_row_pair", "column_pole", "inadmissible_column", "positive_eight"))
            assert counts["exact_tests"] == counts["positive_eight"]
        print(json.dumps(dict(seed=seed, **item, branches=branches, counts=total), sort_keys=True),
              flush=True)
        grand_total.update(total)
    print(json.dumps(dict(total=grand_total), sort_keys=True), flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    scan(json.loads(Path("WitnessForcedHoleColumns.anchors.json").read_text())["anchors"])
