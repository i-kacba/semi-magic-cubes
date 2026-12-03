#!/usr/bin/env python3
"""Move either projection of a two-gap fibre and solve the other slope equation."""

import json
from collections import Counter
from itertools import product
from pathlib import Path
from sys import argv, set_int_max_str_digits
from fractions import Fraction as Q

from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import WORDS, add, arm, multiple, point
from WitnessOffAxisBandJoin import additive, primitive, transpose
from WitnessRationalSupport import witness


TRIPLES = [
    w for w in product(range(-2,3), repeat=3)
    if all(w) and sum(map(abs,w))<=4
]


def inputs(checkpoint):
    previous = json.loads(Path(checkpoint).read_text().splitlines()[0])["inputs"]
    seen = {tuple(tuple(map(int,row)) for row in item["roots"]) for item in previous}
    produced = 0
    with Path("witness_fixed_sum.eight_cube.jsonl").open() as source:
        for i,line in enumerate(source,1):
            g = primitive(additive(json.loads(line)["square_roots"]))
            if g in seen:
                continue
            seen.add(g)
            yield f"archive-{i}",g
            produced += 1
            if produced==8:
                break


def third_arm(marks,w):
    D = marks[0][1]**3-marks[0][0]**3
    assert D!=0
    P = None
    for (a,b),i in zip(marks,w,strict=True):
        P = add(P,multiple(point(D,a,b),i))
    if P is None or P[0]==0:
        return None
    X,Y = P
    x,y = (-Y-36*D)/(6*X),(36*D-Y)/(6*X)
    assert y**3-x**3 == D
    return x,y


def charts(G):
    for trans in (False,True):
        rows = transpose(G) if trans else G
        full = tuple(tuple(map(Q,row)) for row in rows if all(row))
        incomplete, = [tuple(map(Q,row)) for row in rows if not all(row)]
        a,b = (j for j in range(3) if incomplete[j])
        c = 3-a-b
        first = tuple((row[a],row[b]) for row in (*full,incomplete))
        second = tuple((row[a],row[c]) for row in full)
        yield full,(a,b,c),first,second


def examine(full, columns, point_xy, reverse, counts):
    a,b,c = columns
    if reverse:
        b,c = c,b
    counts["labels"] += 1
    if point_xy is None:
        counts["pole"] += 1
        return
    x,y = point_xy
    x0,z0 = full[0][a],full[0][c]
    forced = x**3+z0**3-x0**3
    known = (*full[0],*full[1],x,y)
    if min(*known,forced)<=0 or len(set(known))!=8 or forced in {u**3 for u in known}:
        counts["inadmissible"] += 1
        return
    assert x!=x0
    counts["eligible"] += 1
    third_values = {a:x**3, b:y**3, c:forced}
    permuted = square((tuple(u**3 for u in full[0]), tuple(u**3 for u in full[1]),
                       tuple(third_values[j] for j in range(3))))
    assert len({sum(row) for row in (*permuted,*transpose(permuted))})==1
    z = cube_root(forced)
    if z is None:
        return
    delta = x-x0
    m = (z-z0)/delta
    assert delta**2*m**3+3*z0*delta*m**2+3*z0**2*m==x**2+x*x0+x0**2
    roots = dict(zip((a,b,c),(x,y,z),strict=True))
    witness(square((*full,tuple(roots[j] for j in range(3)))))


def run(data):
    assert len(TRIPLES)==32 and len(WORDS)==12
    grand = Counter()
    for source,G in data:
        stats = []
        for full,columns,first,second in charts(G):
            first_stats, second_stats = Counter(), Counter()
            for w in TRIPLES:
                examine(full,columns,third_arm(first,w),False,first_stats)
            for w in WORDS:
                examine(full,columns,arm(*second,w),True,second_stats)
            stats.append(dict(columns=columns,first=first_stats,second=second_stats))
            grand.update(first_stats)
            grand.update(second_stats)
        print(json.dumps(dict(source=source,charts=stats),sort_keys=True),flush=True)
    print(json.dumps(dict(total=grand),sort_keys=True),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    data = list(inputs(argv[1]))
    assert len(data)==8
    print(json.dumps(dict(inputs=[dict(name=n,roots=G) for n,G in data])),flush=True)
    run(data)
