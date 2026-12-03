#!/usr/bin/env python3
"""Extend the b=2241 row pair using two rounds on the first column gap."""

import json
from itertools import product
from pathlib import Path

from WitnessGapJoin import cube_root, square, witness
from WitnessFermatCycle import Q
from WitnessVaryingTrades import third


LOWER = (188, 225, 2241)
UPPER = (279, 298, 2242)
H = LOWER[1]**3 - LOWER[0]**3
K = LOWER[2]**3 - LOWER[0]**3


def advance(points):
    new = (third(p, q, 1) for p, q in product(points, repeat=2))
    return list(dict.fromkeys((*points, *(p for p in new if p is not None))))


def run():
    known = LOWER + UPPER
    seeds = [(Q(225), Q(188)), (Q(298), Q(279)), (Q(-188), Q(-225)), (Q(-279), Q(-298))]
    first = advance(seeds)
    points = advance(first)
    positive = nonintegral = eight = 0
    lifts = []
    controls = {}
    for y, x in points:
        assert y**3 - x**3 == H
        if min(x, y) <= 0:
            continue
        positive += 1
        nonintegral += x.denominator > 1 or y.denominator > 1
        forced = x**3 + K
        cube_rows = ([Q(r)**3 for r in LOWER], [Q(r)**3 for r in UPPER], [x**3, y**3, forced])
        semimagic = square(cube_rows)
        assert len(set(map(sum, (*semimagic, *zip(*semimagic))))) == 1
        root = cube_root(forced)
        if root is not None:
            lifts.append([str(y), str(x), str(root)])
        if len(set((*known, x, y))) != 8:
            continue
        eight += 1
        if root is not None:
            if root not in (*known, x, y):
                witness(square((LOWER, UPPER, (x, y, root))))
            continue
        for side, outside in (("below", x < LOWER[0]), ("above", x > UPPER[0])):
            if outside:
                height = max(y.numerator, x.numerator, y.denominator, x.denominator)
                previous = controls.get(side)
                if previous is None or height < previous[0]:
                    controls[side] = (height, [str(y), str(x), str(forced)])

    evidence = {side: values for side, (_, values) in controls.items()}
    result = dict(first=len(first), final=len(points), positive=positive, nonintegral=nonintegral,
                  eight=eight, lifts=lifts, controls=evidence)
    Path("WitnessFixedColumnTranslate.data.json").write_text(json.dumps(result) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    run()
