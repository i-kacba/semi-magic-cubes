#!/usr/bin/env python3
"""Compare the other column pairs and extend the two transposed R34 controls."""

import json
import sys
from math import lcm
from pathlib import Path

from WitnessFermatCycle import Q
from WitnessFixedColumnTranslate import LOWER, UPPER, advance
from WitnessGapJoin import cube_root, square, witness


def arrange(row, order):
    return tuple(row[i] for i in order)


def scan(label, lower, upper, control_denominator=1):
    h = lower[1]**3 - lower[0]**3
    k = lower[2]**3 - lower[0]**3
    assert h > 0
    assert h == upper[1]**3 - upper[0]**3
    assert k == upper[2]**3 - upper[0]**3
    seeds = [(lower[1], lower[0]), (upper[1], upper[0]),
             (-lower[0], -lower[1]), (-upper[0], -upper[1])]
    first = advance(seeds)
    points = advance(first)
    positive = nonintegral = eight = positive_forced = 0
    lifts = []
    control = None
    for y, x in points:
        assert y**3 - x**3 == h
        if min(x, y) <= 0:
            continue
        positive += 1
        nonintegral += x.denominator > 1 or y.denominator > 1
        forced = x**3 + k
        cube_rows = ([r**3 for r in lower], [r**3 for r in upper], [x**3, y**3, forced])
        m = square(cube_rows)
        assert len(set(map(sum, (*m, *zip(*m))))) == 1
        if len(set((*lower, *upper, x, y))) != 8:
            continue
        eight += 1
        if forced <= 0:
            continue
        positive_forced += 1
        root = cube_root(forced)
        if root is not None:
            lifts.append([str(y), str(x), str(root)])
            if root not in (*lower, *upper, x, y):
                witness(square((lower, upper, (x, y, root))))
            continue

        if control_denominator > 1:
            for prime in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61):
                if control_denominator % prime and (x.denominator % prime == 0 or y.denominator % prime == 0):
                    height = max(y.numerator, x.numerator, y.denominator, x.denominator)
                    if control is None or height < control[0]:
                        control = (height, dict(point=[str(y), str(x)], forced=str(forced), prime=prime))
                    break

    return dict(label=label, rows=[list(map(str, lower)), list(map(str, upper))],
                gap=str(h), offset=str(k), first=len(first), final=len(points),
                positive=positive, nonintegral=nonintegral, eight=eight,
                positive_forced=positive_forced, lifts=lifts, control=control[1] if control else None)


def run(mode):
    if mode != "compare":
        raise SystemExit("usage: WitnessTransposedSecants.py compare")
    checkpoint = json.loads(Path("WitnessFixedColumnTranslate.data.json").read_text())
    print(json.dumps(dict(label="pair01", inherited=checkpoint)), flush=True)
    for label, order in (("pair02", (0, 2, 1)), ("pair12", (1, 2, 0))):
        print(json.dumps(scan(label, arrange(tuple(map(Q, LOWER)), order),
                              arrange(tuple(map(Q, UPPER)), order))), flush=True)

    with Path("WitnessTransposedSecants.controls.jsonl").open("w") as out:
        for label, order in (("below", (2, 1, 0)), ("above", (0, 2, 1))):
            y, x, _ = map(Q, checkpoint["controls"][label])
            lower = arrange((Q(188), Q(279), x), order)
            upper = arrange((Q(225), Q(298), y), order)
            result = scan(label, lower, upper, lcm(x.denominator, y.denominator))
            print(json.dumps(result), file=out, flush=True)


if __name__ == "__main__":
    run(sys.argv[1])
