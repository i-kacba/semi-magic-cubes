#!/usr/bin/env python3
"""Construct ordered short middle relations and join exact column profiles."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import add, arm, multiple, point
from WitnessMovingHalfBands import decode
from WitnessRationalSupport import witness
from WitnessSingleSecantCosets import secant_axes

DATA = Path("../jobs/axial-secant-archive-audit")


def records(name):
    with (DATA / name).open() as source:
        yield from map(json.loads, source)


def print_record(**data):
    print(json.dumps(data), flush=True)


def gap(pair):
    return pair[1]**3-pair[0]**3


def arrange(D, h, later):
    H, P2 = (point(Q(D),*map(Q,p)) for p in (h,later))
    P0 = multiple(H,2)
    P1 = add(P2,H)
    return decode(D,P0),decode(D,P1),tuple(map(Q,later))


def sorted_positive(rows):
    if None in rows:
        return False
    a,b,c = (row[0] for row in rows)
    return 0<a<b<c and len({r for row in rows for r in row})==6


def axis_code(rows):
    rows = tuple(tuple(map(Q,row)) for row in rows)
    return tuple(tuple(r/rows[0][0] for r in pair) for pair in rows)


def type_holds(rows):
    D = Q(gap(rows[0]))
    p,q,r = (point(D,*map(Q,pair)) for pair in rows)
    return p == multiple(add(q,multiple(r,-1)),2)


def archive_checks():
    for name in ("seed-grids.jsonl","primitive-grids.jsonl"):
        stats = Counter()
        closest = None
        for row in records(name):
            stats["records"] += 1
            flags = {}
            for ax in ("H","V"):
                flags[ax] = type_holds(row[ax])
                stats[ax] += flags[ax]
            floor = row["floor"]
            val = row["hole_value"]
            rel = Q(min(val-floor**3,(floor+1)**3-val),(floor+1)**3-floor**3)
            if closest is None or rel < closest[0]:
                closest = (rel, row, flags)
        print_record(archive=name, stats=stats)
        if name=="primitive-grids.jsonl":
            print_record(near=closest[1],relative_error=str(closest[0]),type_matches=closest[2])
    stats = Counter()
    for _, marks in records("gap-marks.jsonl"):
        stats["gaps"] += 1
        for rows in combinations(marks,3):
            stats["triples"] += 1
            if type_holds(rows):
                stats["matches"] += 1
                print_record(archived_relation=rows)
    print_record(archive="gap-marks.jsonl",stats=stats)


def forbidden():
    charts = [((564,1080),(792,1164),(5472,5484)),
              ((564,792),(1080,1164),(107,683)),
              ((708,2344),(2354,2946),(3812,4080)),
              ((708,2354),(2344,2946),(5199,5351))]
    return [gap(p[0]) for p in charts]+[82348059456]


def strips(limit):
    avoid = forbidden()
    for D, marks in records("gap-marks.jsonl"):
        if D >= limit:
            break
        if any(cube_root(Q(D,d)) is not None for d in avoid):
            continue
        for i,j in combinations(range(len(marks)),2):
            h, later = marks[i],marks[j]
            if h[1]**3 >= 2*h[0]**3:
                continue
            rows = arrange(D,h,later)
            if not sorted_positive(rows):
                continue
            assert type_holds(rows)
            yield D,marks,(i,j),rows


def glue(a,b,stats):
    side = b[0][0]/a[0][0]
    rows = tuple((p[0],p[1],q[1]/side) for p,q in zip(a,b))
    flat = [x for row in rows for x in row]
    if min(flat)>0 and len(set(flat))==9:
        witness(square(rows))
    stats["repeated_join"] += 1


def known_supports():
    return {tuple(x/min(p) for x in sorted(p))
             for row in records("primitive-grids.jsonl")
             if (p := [Q(y) for y in row["roots"] if y])}


def transverse(rs, known, stats):
    a,b = rs[0]
    best = None
    for j in (1,2):
        d,e = rs[j]
        tail = rs[3-j][0]
        for w in ((2,0),(0,2),(2,-1),(-1,2),(2,1),(1,2)):
            stats["transverse_labels"] += 1
            pair = arm((a,d),(b,e),w)
            if pair is None:
                continue
            z,t = pair
            if z<=b:
                continue
            vals = z**3+tail**3-a**3
            g = (rs[0]+(z,),rs[j]+(t,),rs[3-j]+(None,))
            eight = [r for row in g for r in row if r is not None]
            if min(*eight,vals)<=0 or len(set(eight))!=8 or vals in {r**3 for r in eight}:
                continue
            stats["eligible"] += 1
            mat = square(tuple(tuple(vals if r is None else r**3 for r in row) for row in g))
            total, = {sum(row) for row in (*mat,*zip(*mat))}
            root = cube_root(vals)
            if root is not None:
                witness(square((g[0],g[1],rs[3-j]+(root,))))
            fresh = tuple(r/min(eight) for r in sorted(eight)) not in known
            stats["fresh"] += fresh
            compare = max(r.numerator.bit_length()+r.denominator.bit_length() for r in eight)
            hit = dict(j=j,word=w,edge=list(map(str,pair)),forced=str(vals),total=str(total))
            hit["zero_secants"] = not secant_axes(g,vals)
            stats["zero_secants"] += hit["zero_secants"]
            if best is None or (not hit["zero_secants"],compare)<best[0]:
                best = (not hit["zero_secants"],compare),hit
    return best[1] if best else None


def scan(limit):
    known = known_supports()
    profile = defaultdict(list)
    stats = Counter()
    cases = []
    for D,marks,label,rs in strips(limit):
        stats["strips"] += 1
        for k in (0,1):
            aligned = rs if k==0 else tuple(tuple(reversed(p)) for p in rs)
            aligned = axis_code(aligned)
            kkey = tuple(row[0] for row in aligned[1:])
            if aligned not in profile[kkey]:
                for old in profile[kkey]:
                    stats["profile_hits"] += 1
                    glue(aligned,old,stats)
                profile[kkey].append(aligned)
        best = transverse(rs,known,stats)
        cases.append(dict(D=D,marks=marks,label=label,strip=[list(map(str,p)) for p in rs],
                          control=best))
    print_record(limit=limit, stats=stats, profile_count=len(profile))
    for case in cases:
        print_record(**case)


def zero_pivot():
    known = known_supports()
    for row in records("rank-sample.jsonl"):
        if 10**7<=row["D"]<10**9:
            stats = Counter()
            rows = tuple(tuple(map(Q,p)) for p in row["marks"])
            control = transverse(rows,known,stats)
            print_record(seed=row,stats=stats,control=control)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    if argv[1]=="archive":
        archive_checks()
    elif argv[1]=="zero":
        zero_pivot()
    else:
        scan(int(argv[1]))
