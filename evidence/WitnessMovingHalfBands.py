#!/usr/bin/env python3
"""Build symmetric pairs of moving rows about a rational half point."""

from collections import Counter
from fractions import Fraction as Q
import json
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessBandCosets import certificate, read_bands
from WitnessCubeClassJoin import cube_root
from WitnessDriftMordellSearch import primes
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import WORDS, add, arm, multiple, point
from WitnessMovingGapSlopes import charts
from WitnessOffAxisBandJoin import additive, primitive
from WitnessRationalSupport import witness


RECORDS = (31, 36)
OFFSETS = ((-1, 1, 0), (-1, 0, 1), (0, 1, -1), (0, 2, -2))


def negate(p):
    return None if p is None else (p[0], -p[1])


def decode(D, p):
    if p is None or not p[0]:
        return None
    x, y = p
    a, b = (-y-36*D)/(6*x), (36*D-y)/(6*x)
    assert b**3-a**3 == D
    return a, b


def mirror(marks, center, offset):
    R = marks[center]
    order = (R, *(p for i, p in enumerate(marks) if i != center))
    D = R[1]**3-R[0]**3
    r, s, t = (point(D, *p) for p in order)
    a, b, c = offset
    T = add(multiple(r, a), add(multiple(s, b), multiple(t, c)))
    P, U = add(r, T), add(r, negate(T))
    assert add(P, U) == add(r, r)
    p, q = decode(D, P), decode(D, U)
    if p is None or q is None or (p in marks and q in marks):
        return None
    if min(*p, *q, *R) <= 0 or len({*p, *q, *R}) != 6:
        return None
    return (*sorted((p, q)), R)


def key(band):
    rows = sorted(tuple(sorted(r)) for r in band)
    a = rows[0][0]
    return tuple(tuple(Q(x)/a for x in r) for r in rows)


def parse_r75(path):
    data = json.loads(Path(path).read_text().splitlines()[0])["inputs"]
    gaps = set()
    for item in data:
        for _, _, marks, _ in charts(tuple(map(tuple, item["roots"]))):
            a, b = marks[0]
            gaps.add(b**3-a**3)
    return gaps


def examine(rows, column, old_keys, old_gaps, old_H, stats):
    p, q, r = rows
    a,b = p
    d,e = q
    l,m = r
    pair = arm((a,d), (b,e), column)
    if pair is None:
        stats["column_pole"] += 1
        return None
    c,f = pair
    H = c**3-a**3
    D = b**3-a**3
    F = l**3+H
    assert H == f**3-d**3
    present = (a,b,c,d,e,f,l,m)
    if min(*present,F) <= 0 or len(set(present)) < 8 or F in {x**3 for x in present}:
        stats["inadmissible"] += 1
        return None
    filled = ((a,b,c),(d,e,f))
    nine = tuple(tuple(x**3 for x in trio) for trio in filled)+((l**3,m**3,F),)
    values = square(nine)
    totals = [sum(row) for row in (*values,*zip(*values))]
    assert len(set(totals)) == 1
    z = cube_root(F)
    if z is not None:
        witness(square((*filled,(l,m,z))))
    if H == old_H or key(filled) in old_keys or any(
        cube_root(g/h) is not None for g in (D,abs(H),abs(H-D)) for h in old_gaps):
        stats["archive_overlap"] += 1
        return None
    stats["eligible"] += 1
    fail = next((p for p in primes(500) if F.denominator % p and
                 pow(F.numerator * pow(F.denominator,-1,p) % p,(p-1)//3,p) not in (0,1)), None)
    return D,H,pair,F,fail


def run(r75, r79, r76):
    old_gaps = parse_r75(r75)
    old_keys = {key(rows) for _, rows in read_bands([r79,r76])}
    print(json.dumps(dict(records=RECORDS,r75_first_gaps=sorted(map(int,old_gaps)))),flush=True)
    total = Counter()
    best = None
    changes = set()
    for index,line in enumerate(Path("witness_fixed_sum.eight_cube.jsonl").read_text().splitlines(),1):
        if index not in RECORDS:
            continue
        g = primitive(additive(json.loads(line)["square_roots"]))
        for axis,(full, cols, marks, _) in enumerate(charts(g)):
            stats = Counter()
            H0 = full[0][cols[2]]**3-full[0][cols[0]]**3
            D = marks[0][1]**3-marks[0][0]**3
            print(json.dumps(dict(chart=[index,axis],marks=[[int(x) for x in p] for p in marks],
                                  old_H=int(H0))),flush=True)
            for center in range(3):
                for i,offset in enumerate(OFFSETS):
                    stats["halves"] += 1
                    stats["labels"] += len(WORDS)
                    rows = mirror(marks, center, offset)
                    if rows is None:
                        stats["bad_half"] += len(WORDS)
                        continue
                    stats["positive_halves"] += 1
                    for j,column in enumerate(WORDS):
                        hit = examine(rows,column,old_keys,old_gaps,H0,stats)
                        if hit is None:
                            continue
                        D,H,extra,F,fail = hit
                        changes.add((D,H))
                        size = max(max(x.numerator.bit_length(), x.denominator.bit_length())
                                   for x in (*rows[0], *rows[1], *rows[2], *extra))
                        if best is None or size < best[0]:
                            pts = [point(D,*row) for row in rows]
                            cert = certificate(D,*pts)
                            best = (size,dict(chart=[index,axis], indexes=[center,i,j],
                                              rows=[list(map(str,r)) for r in rows],
                                              column=list(map(str,extra)), gap=str(D),
                                              shift=str(H), forced=str(F), fail=fail, certificate=cert))
            total.update(stats)
            print(json.dumps(dict(chart=[index,axis],stats=stats)),flush=True)
    assert total["labels"] == sum(total[k] for k in ("bad_half","column_pole","inadmissible",
                                                    "archive_overlap","eligible"))
    print(json.dumps(dict(total=total,distinct_gap_pairs=len(changes),
                          first_gaps=len({D for D,H in changes}),control=best[1] if best else None)),
          flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    run(*argv[1:])
