#!/usr/bin/env python3
"""Join exact row shapes from bands with both starts generated on a cube-gap curve."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessCubeClassJoin import cube_root, signature
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import WORDS, arm
from WitnessMovingGapSlopes import TRIPLES, charts, third_arm
from WitnessOffAxisBandJoin import additive, primitive, valuation
from WitnessRationalSupport import witness


def inputs(checkpoints):
    seen = set()
    for checkpoint in checkpoints:
        entries = json.loads(Path(checkpoint).read_text().splitlines()[0])["inputs"]
        seen.update(tuple(tuple(map(int,row)) for row in item["roots"]) for item in entries)
    found = 0
    with Path("witness_fixed_sum.eight_cube.jsonl").open() as source:
        for i,line in enumerate(source,1):
            g = primitive(additive(json.loads(line)["square_roots"]))
            if g in seen:
                continue
            seen.add(g)
            yield f"archive-{i}",g
            found += 1
            if found==4:
                return


def generated(marks, stats):
    points = set()
    for w in TRIPLES:
        p = third_arm(marks,w)
        if p is not None and 0<p[0]<p[1] and p not in marks:
            points.add(p)
    stats["fresh_points"] = len(points)
    for (a,b),(d,e) in combinations(sorted(points),2):
        stats["moving_pairs"] += 1
        for word in WORDS:
            stats["column_words"] += 1
            move = arm((a,d),(b,e),word)
            if move is None:
                continue
            z,w = move
            if min(z,w)<=0 or len({a,b,d,e,z,w})!=6:
                continue
            stats["positive_bands"] += 1
            band = tuple(sorted((a,b,z))),tuple(sorted((d,e,w)))
            if rank_three(band):
                stats["rank_three_bands"] += 1
            yield band


def rank_three(band):
    a,b = band
    ratios = (a[i]*b[j]/(a[j]*b[i]) for i,j in ((1,2),(0,2),(0,1)))
    radicands = [q.numerator**3+2*q.denominator**3 for q in ratios]
    rows = [tuple(valuation(n,p)%3 for n in radicands)
            for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79)]
    return any((a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%3
               for (a,b,c),(d,e,f),(g,h,i) in combinations(filter(any,rows),3))


def read(row):
    x,y,z = (v**3 for v in row)
    d = y-x
    return (z-y)/d,d,x/d


def join(bands):
    shapes = defaultdict(set)
    exact = defaultdict(list)
    for band in bands:
        shape,d,start = read(band[0])
        other,e,t = read(band[1])
        assert shape==other and d==e and start!=t
        for row,x in zip(band,(start,t),strict=True):
            shapes[shape].add(x)
            code = signature(d.numerator*d.denominator**2)
            groups = exact[shape,code]
            for ref,starts in groups:
                s = cube_root(ref/d)
                if s is None:
                    continue
                if x in starts:
                    break
                starts[x] = tuple(s*v for v in row)
                if len(starts)>=3:
                    for R in combinations(starts.values(),3):
                        if len({v for r in R for v in r})==9:
                            witness(square(R))
                break
            else:
                groups.append((d,{x:row}))
    groups = [s for L in exact.values() for _,s in L]
    total = dict(bands=len(bands), shapes=len(shapes),
                 shape_start_max=max(map(len,shapes.values()),default=0),
                 exact_classes=len(groups),exact_start_max=max(map(len,groups),default=0))
    print(json.dumps(dict(total=total),sort_keys=True),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    data = list(inputs(argv[1:]))
    assert len(data)==4
    print(json.dumps(dict(inputs=[dict(name=n,roots=g) for n,g in data])),flush=True)
    band_list = []
    for name,g in data:
        metrics = []
        for full,_,marks,_ in charts(g):
            stats = Counter()
            band_list.append(full)
            band_list.extend(generated(marks,stats))
            metrics.append(stats)
        print(json.dumps(dict(source=name,charts=metrics),sort_keys=True),flush=True)
    join(band_list)
