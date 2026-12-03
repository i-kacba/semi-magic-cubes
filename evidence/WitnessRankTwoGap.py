#!/usr/bin/env python3
"""Generate chords and tangents on the fixed difference curve, then test e³."""

import json
import argparse
from itertools import combinations_with_replacement
from sys import set_int_max_str_digits

from WitnessFermatCycle import Q, cube_root
from WitnessRankTwo import S, complete

GAP = 619**3 - 618**3
MARKED = ((178, 165), (115, 72), (619, 618))
A = S - 618**3
B = S - 619**3


def third(p, q, weights):
    u, v = weights
    r, h = p
    a, b = (v*h*h, u*r*r) if p == q else (q[0]-r, q[1]-h)
    lead = u*a**3 - v*b**3
    if lead == 0:
        return None
    if p == q:
        t = -3*(u*r*a*a - v*h*b*b) / lead
    else:
        t = 3*(u*r*r*a - v*h*h*b) / lead
    out = r+t*a, h+t*b
    assert u*out[0]**3 - v*out[1]**3 == GAP
    return out


def advance(points, weights):
    out = set(points)
    attempts = 0
    for pair in combinations_with_replacement(sorted(points), 2):
        attempts += 1
        fresh = third(*pair, weights)
        if fresh is not None:
            out.add(fresh)
    return out, attempts


def inspect(points, stage, attempts):
    positive = 0
    positive_forced = 0
    hits = []
    for r, h in sorted(points):
        assert r**3 - h**3 == GAP
        if min(r, h) <= 0:
            continue
        positive += 1
        v = A - r**3
        if v <= 0:
            continue
        positive_forced += 1
        e = cube_root(v)
        if e is None:
            continue
        assert e**3 + h**3 == B
        hits.append(dict(r=str(r), h=str(h), e=str(e), result=complete(e, (r,), (h,))))
    print(json.dumps(dict(stage=stage, chords_and_tangents=attempts, pairs=len(points),
                          positive_pairs=positive, positive_forced=positive_forced, shared_cubes=hits)),
          flush=True)


def ratio_search():
    points = {(Q(178, 675), Q(165, 675)), (Q(115, 678), Q(72, 678))}
    for stage in range(1, 4):
        points, attempts = advance(points, (B, A))
        positive = 0
        hits = []
        for x, y in sorted(points):
            assert B*x**3 - A*y**3 == GAP
            if min(x, y) <= 0:
                continue
            positive += 1
            assert x > y
            e = cube_root(GAP / (x**3-y**3))
            if e is None:
                continue
            r, h = x*e, y*e
            assert e**3 + r**3 == A and e**3 + h**3 == B
            hits.append(dict(r=str(r), h=str(h), e=str(e), result=complete(e, (r,), (h,))))
        print(json.dumps(dict(stage=stage, chords_and_tangents=attempts, pairs=len(points),
                              positive_ratios=positive, shared_cubes=hits)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ratio", action="store_true")
    args = parser.parse_args()
    set_int_max_str_digits(0)
    if args.ratio:
        ratio_search()
        return
    points = {(Q(r), Q(h)) for r, h in MARKED} | {(Q(-h), Q(-r)) for r, h in MARKED}
    for stage in range(1, 3):
        points, attempts = advance(points, (1, 1))
        inspect(points, stage, attempts)


if __name__ == "__main__":
    main()
