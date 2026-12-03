#!/usr/bin/env python3
"""Extend the extreme columns of the lower R35 eight-cell control."""

import json
from pathlib import Path

from WitnessFermatCycle import Q, cube_root
from WitnessFixedColumnTranslate import H, advance
from WitnessGapJoin import square, witness


def rows_from_control(record):
    a, b, _ = map(Q, record["rows"][0])
    d, e, _ = map(Q, record["rows"][1])
    y, x = map(Q, record["control"]["point"])
    return (a, x, d), (b, y, e)


def run():
    comparisons = [json.loads(row) for row in Path("WitnessTransposedSecants.compare.jsonl").read_text().splitlines()]
    controls = {item["label"]: item for item in
                map(json.loads, Path("WitnessTransposedSecants.controls.jsonl").read_text().splitlines())}
    old_gaps = [Q(H)] + [Q(row["gap"]) for row in comparisons if row["label"] != "pair01"]
    old_gaps += [Q(controls[label]["gap"]) for label in ("below", "above")]
    lower, upper = rows_from_control(controls["below"])
    a, b, c = lower
    d, e, f = upper
    gap = b**3 - a**3
    offset = c**3 - a**3
    assert 0 < gap == e**3 - d**3 and 0 < offset == f**3 - d**3
    assert all(cube_root(gap / g) is None for g in old_gaps)

    seeds = [(b, a), (e, d), (-a, -b), (-d, -e)]
    first = advance(seeds)
    points = advance(first)
    positive = nonintegral = eight = positive_forced = unequal = 0
    lifts = []
    control = None
    fixed = lower + upper
    for y, x in points:
        assert y**3 - x**3 == gap
        if min(x, y) <= 0:
            continue
        positive += 1
        nonintegral += x.denominator > 1 or y.denominator > 1
        if len(set((*fixed, x, y))) != 8:
            continue
        eight += 1
        forced = x**3 + offset
        if forced <= 0:
            continue
        positive_forced += 1
        values = square(([r**3 for r in lower], [r**3 for r in upper], [x**3, y**3, forced]))
        assert len(set(map(sum, (*values, *zip(*values))))) == 1
        root = cube_root(forced)
        if root is not None:
            lifts.append(list(map(str, (y, x, root))))
            if root not in (*fixed, x, y):
                witness(square((lower, upper, (x, y, root))))
        if x.denominator != y.denominator:
            unequal += 1
            height = max(y.numerator, x.numerator, y.denominator, x.denominator)
            if root is None and (control is None or height < control[0]):
                control = (height, dict(point=list(map(str, (y, x))), forced=str(forced),
                                        denominators=[y.denominator, x.denominator]))

    print(json.dumps(dict(rows=[list(map(str, lower)), list(map(str, upper))],
                          gap=str(gap), offset=str(offset), first=len(first), final=len(points),
                          positive=positive, nonintegral=nonintegral, eight=eight,
                          positive_forced=positive_forced, unequal_denominators=unequal,
                          lifts=lifts, control=control[1] if control else None)), flush=True)


if __name__ == "__main__":
    run()
