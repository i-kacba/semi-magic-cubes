#!/usr/bin/env python3
"""Use three distinct abscissae and quotient by simultaneous ordinate sign."""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

from WitnessCoupledStepRatios import SYSTEMS, cube_root
from WitnessGapJoin import square
from WitnessParabolicResidual import marked, quartic, scale_at
from WitnessRationalSupport import witness


def interpolate(H, K, P, R, S):
    x, y = P
    j, k = R[0]-x, S[0]-x
    m, n = (R[1]-y)/j, (S[1]-y)/k
    a = (n-m)/(k-j)
    b = m-a*j
    A = a*a+3*H*H
    B = 2*a*b-12*H*(K-H)+12*H*H*x
    r = x-B/A-j-k
    h = r-x
    s = y+b*h+a*h*h
    assert s*s == quartic(H, K, r)
    return r, abs(s)


def axis(H, K, left, right, prior):
    seeds = [marked(H, K, row) for row in (left, right)]
    seeds.extend(dict.fromkeys((Q(v["r"]), abs(Q(v["ordinate"]))) for v in prior))
    assert len(seeds) == 6 and len({r for r, _ in seeds}) == 6
    assert all(s > 0 and s*s == quartic(H, K, r) for r, s in seeds)

    old = {r for r, _ in seeds}
    old_hits, sign_choices = 0, []
    fresh = {}
    for P, R, S in combinations(seeds, 3):
        counts = [0, 0, 0]
        for i, j in product((1, -1), repeat=2):
            r, s = interpolate(H, K, P, (R[0], i*R[1]), (S[0], j*S[1]))
            if r in old:
                old_hits += 1
                counts[0] += 1
            elif r <= 0:
                counts[1] += 1
            else:
                assert r not in fresh or fresh[r] == s
                fresh[r] = s
                counts[2] += 1
        sign_choices.append(counts)

    tested, starts = [], set()
    for r, ordinate in fresh.items():
        scale = scale_at(H, K, r, ordinate)
        if scale is None:
            continue
        u, value = scale
        t = cube_root(value)
        point = dict(r=str(r), scale=str(value), start=None)
        if t is not None:
            x = u*t
            assert (x+t)**3-x**3 == H and (x+(1+r)*t)**3-x**3 == K
            point["start"] = str(x)
            starts.add(x**3)
        tested.append(point)
    return dict(raw=4*len(sign_choices), old_hits=old_hits, triples=sign_choices,
                fresh=list(map(str, fresh)), tested=tested), starts


def scan(index):
    prior = json.loads(Path(f"WitnessParabolicResidual.{index}.scan.jsonl").read_text())
    lo, hi, d, y, z = SYSTEMS[index]
    lo, hi = tuple(a*d for a in lo), tuple(a*d for a in hi)
    H, K = (lo[j]**3-lo[0]**3 for j in (1, 2))
    V, W = hi[0]**3-lo[0]**3, y**3-lo[1]**3
    R, C = (0, V, W), (0, H, K)
    rows, new_h = axis(H, K, lo, hi, prior["rows"])
    cols, new_v = axis(V, W, (lo[1], hi[1], y), (lo[2], hi[2], z), prior["cols"])
    h0, v0 = {lo[0]**3, hi[0]**3}, {lo[1]**3, lo[2]**3}
    left = {x-r for x in h0 | new_h for r in R if x > r}
    right = {x-c for x in v0 | new_v for c in C if x > c}
    joins = []
    for T in sorted(left & right):
        values = tuple(tuple(T+r+c for c in C) for r in R)
        grid = square(values)
        assert len(set(map(sum, (*grid, *zip(*grid))))) == 1
        roots = tuple(tuple(cube_root(v) for v in row) for row in values)
        count = sum(x is not None for line in roots for x in line)
        distinct = len(set(sum(values, ()))) == 9
        joined_new = any(T+r in new_h for r in R) or any(T+c in new_v for c in C)
        joins.append(dict(base=str(T), generated=joined_new, cubical_cells=count,
                          distinct=distinct, forced=str(values[2][0])))
        if count == 9 and distinct:
            witness(square(roots))
    print(json.dumps(dict(system=index, rows=rows, cols=cols, joins=joins)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("system", type=int, choices=SYSTEMS)
    scan(parser.parse_args().system)
