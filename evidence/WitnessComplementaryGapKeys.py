#!/usr/bin/env python3
"""Join two exact difference-curve rosters on secant-derived denominators."""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd, prod
from pathlib import Path

from sympy import factorint

from complete import cube_pairs, cube_root_floor, triples
from WitnessGapJoin import square
from WitnessRationalSupport import witness


SEEDS = {13: (191611, 23863483), 14: (203833, 1548729)}


def third(p, q):
    a, b = p
    u, v = (b**2, a**2) if p == q else (q[0] - a, q[1] - b)
    lead = u**3 - v**3
    if lead == 0:
        return None
    coefficient = -3 * (a*u**2 - b*v**2) if p == q else 3 * (a**2*u - b**2*v)
    t = coefficient / lead
    return a + t*u, b + t*v


def denominator_keys(marked, i):
    anchors = [tuple(map(Q, (row[i+1], row[i]))) for row in marked]
    points = anchors + [(-x, -y) for y, x in anchors]
    generated = {p for a, b in combinations_with_replacement(points, 2)
                 if (p := third(a, b)) is not None}
    gap = anchors[0][0]**3 - anchors[0][1]**3
    assert all(y**3-x**3 == gap and y.denominator == x.denominator
               for y, x in generated)
    return sorted({x.denominator for y, x in generated
                   if 0 < x < y and x.denominator > 1})


def representations(gap, d):
    D = gap*d**3
    fs = sorted((int(p), int(k)) for p, k in factorint(D).items())
    assert prod(p**k for p, k in fs) == D
    steps = sorted(t for powers in product(*(range(k+1) for _, k in fs))
                   if (t := prod(p**i for (p, _), i in zip(fs, powers)))**3 < D)
    pairs = [(cube_root_floor(x), cube_root_floor(y)) for x, y in cube_pairs(D, steps)]
    return fs, [(x, y) for x, y in pairs if gcd(x, d) == 1]


def inspect(index):
    H, K = SEEDS[index]
    assert Path("seeds-20000.txt").read_text().splitlines()[index-1].split() == [str(H), str(K)]
    marked = [tuple(map(cube_root_floor, row)) for row in triples(H, K)]
    assert len(marked) == 2 and len(set(sum(marked, ()))) == 6
    keys0, keys1 = (denominator_keys(marked, i) for i in range(2))
    print(json.dumps(dict(index=index, gaps=[H, K-H], marked=marked, keys=[keys0, keys1])), flush=True)

    for d in sorted(set(keys0) | set(keys1)):
        fs0, left = representations(H, d)
        fs1, right = representations(K-H, d)
        by_middle = {}
        for y, z in right:
            by_middle[y] = z
        joined = [(x, y, by_middle[y]) for x, y in left if y in by_middle]
        for i, pairs in enumerate((left, right)):
            for a, b in pairs:
                # Choose the missing cube in the opposite direction for each roster.
                numerators = (a**3, b**3, b**3+(K-H)*d**3) if i == 0 else (a**3-H*d**3, a**3, b**3)
                scaled = [tuple((r*d)**3 for r in row) for row in marked]
                grid = square((*scaled, numerators))
                assert len(set(map(sum, (*grid, *zip(*grid))))) == 1
                if min(numerators) <= 0 or len(set(sum(scaled, ()) + numerators)) != 9:
                    continue
                c = cube_root_floor(numerators[2 if i == 0 else 0])
                if c**3 == numerators[2 if i == 0 else 0]:
                    roots = tuple(Q(cube_root_floor(v), d) for v in numerators)
                    witness(square((tuple(map(Q, marked[0])), tuple(map(Q, marked[1])), roots)))
        print(json.dumps(dict(d=d, factors=[fs0, fs1], pairs=[left, right], joined=joined)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int, choices=SEEDS)
    inspect(parser.parse_args().index)
