#!/usr/bin/env python3
"""Complete the second gap from the certified half-coset on R76-1."""

import json
from collections import Counter
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessBandCosets import certificate, read_bands
from WitnessCubeClassJoin import cube_root
from WitnessDriftMordellSearch import diamond, primes
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import add, multiple, point
from WitnessRationalSupport import witness


def records(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines()]


def scan(r79, r76, discovery):
    name = "R76-1"
    rows = dict(read_bands([r79, r76]))[name]
    raw = next(item for item in records(discovery)
               if item["band"] == name and item["edge"] == [0, 1])
    hit, = raw["hits"]
    X, Y = map(Q, hit["point"])
    common_gap = Q(rows[0][1]**3 - rows[0][0]**3)
    half = ((-Y-36*common_gap)/(6*X), (36*common_gap-Y)/(6*X))
    # Clear the left-edge denominators jointly, leaving the far roots rational.
    source = tuple(tuple(map(Q, r)) for r in records(r76)[1]["band"])
    L = lcm(*(x.denominator for r in source for x in r[:2]))
    S = Q(L) * source[0][0] / rows[0][0]
    rows = tuple(tuple(x*L for x in r) for r in source)
    D, H = (rows[0][i]**3-rows[0][0]**3 for i in (1, 2))
    assert 0 < D < H
    assert (D, H) == tuple(rows[1][i]**3-rows[1][0]**3 for i in (1, 2))
    P, T = (point(D, *r[:2]) for r in rows)
    R = point(D, *(x*S for x in half))
    assert add(R, R) == add(P, T)
    cert = certificate(D, P, T, R)
    assert cert is not None
    print(json.dumps(dict(band=name, rescale_from_archive=L, rows=[list(map(str,r)) for r in rows],
                          gap=str(D), outer_gap=str(H),
                          marks=[list(map(str,pt)) for pt in (P,T,R)], certificate=cert)),
          flush=True)

    stats = Counter()
    best = None
    PS = {i: multiple(P, i) for i in range(-3,4)}
    TS = {i: multiple(T, i) for i in range(-3,4)}
    for n,j in diamond(3):
        stats["words"] += 1
        Z = add(R,add(PS[n],TS[j]))
        assert Z is not None
        x,y = Z
        assert x != 0
        a,b = (-y-36*D)/(6*x),(36*D-y)/(6*x)
        assert b**3-a**3 == D
        c = a**3+H
        assert c-b**3 == H-D
        nine = tuple(tuple(q**3 for q in r) for r in rows) + ((a**3,b**3,c),)
        M = square(nine)
        sums = tuple(map(sum, (*M,*zip(*M))))
        assert len(set(sums)) == 1
        if min(a,b,c) <= 0:
            stats["nonpositive"] += 1
            continue
        if len(set(q for r in nine for q in r)) < 9:
            stats["repeated"] += 1
            continue
        stats["positive_distinct"] += 1
        z = cube_root(c)
        if z is not None:
            witness(square((*rows, (a,b,z))))
        fail = next(( (p,c.numerator*pow(c.denominator,-1,p)%p) for p in primes(500)
                     if c.denominator%p and c.numerator*pow(c.denominator,-1,p)%p
                     not in {i**3%p for i in range(p)}), None)
        if best is None or max(a.numerator.bit_length(), a.denominator.bit_length()) < best[0]:
            best = (max(a.numerator.bit_length(), a.denominator.bit_length()),
                    dict(word=[n,j], pair=list(map(str,(a,b))), fail=fail))

    print(json.dumps(dict(stats=stats, control=best[1] if best else None)),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    scan(*argv[1:])
