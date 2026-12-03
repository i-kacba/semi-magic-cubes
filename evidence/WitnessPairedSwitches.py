#!/usr/bin/env python3
"""Move two sum-preserving rectangles meeting only at the old hole."""

from collections import Counter
import json
from itertools import product
from sys import argv, set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessFixedDiagonalGapRatio import CUBES, MODULI
from WitnessFourArmJoin import rosters
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import WORDS, arm
from WitnessRationalSupport import witness


def choices(start, anchor, opposite, counts):
    for word in WORDS:
        uv = arm(start, anchor, word)
        if uv is None:
            counts["pole"] += 1
            continue
        a,b = uv
        shift = start[0]**3-a**3
        v = opposite**3+shift
        if not shift or min(a,b,v)<=0:
            counts["invalid_move"] += 1
            continue
        if any(v.numerator % p not in CUBES[p] or v.denominator % p not in CUBES[p]
               for p in MODULI):
            counts["local_side_failure"] += 1
            continue
        r = cube_root(v)
        if r is None:
            counts["exact_side_failure"] += 1
            continue
        counts["cubical_sides"] += 1
        yield word,(a,b),shift,r


def examine(g, moves, counts):
    (word,(a,b),da,f),(term,(d,e),dd,c) = moves
    p,q,_ = g[2]
    hole = p**3+g[0][2]**3-g[0][0]**3
    ninth = hole+da+dd
    roots = ((a,b,c),(d,e,f),(p,q,None))
    vals = tuple(v**3 if v is not None else ninth for r in roots for v in r)
    if min(vals)<=0 or len(set(vals))!=9:
        counts["ineligible_join"] += 1
        return None
    W = square((vals[:3],vals[3:6],vals[6:]))
    start = square(tuple(tuple(hole if v is None else v**3 for v in r) for r in g))
    totals = [sum(r) for r in (*W,*zip(*W))]
    assert len(set(totals))==1 and totals[0]==sum(start[0])
    z = cube_root(ninth)
    if z is not None:
        witness(square((roots[0],roots[1],(p,q,z))))
    old = set(v for r in g for v in r if v is not None)
    new = set(v for r in roots for v in r if v is not None)
    counts["same_support" if old==new else "changed_support"] += 1
    counts["zero_combined_shift" if da+dd==0 else "changed_hole"] += 1
    return dict(words=[word,term],shifts=list(map(str,(da,dd))),ninth=str(ninth),
                roots=[[None if v is None else str(v) for v in r] for r in roots])


def run(*paths):
    near,_ = rosters(*paths)
    counts = Counter(seeds=len(near))
    control = None
    for label,grid in sorted(near.items()):
        g_count = Counter()
        for axis,g in enumerate((grid,tuple(zip(*grid)))):
            p,q,r = g
            g_count["charts"] += 1
            g_count["labels"] += len(WORDS)**2
            left = list(choices(p[:2],r[:2],q[2],g_count))
            right = list(choices(q[:2],r[:2],p[2],g_count))
            g_count["joined"] += len(left)*len(right)
            for pair in product(left,right):
                result = examine(g,pair,g_count)
                if result is not None and (control is None or sum(map(len,result["shifts"]))<control[0]):
                    control = sum(map(len,result["shifts"])),dict(label=label,axis=axis,**result)
        counts.update(g_count)
    print(json.dumps(dict(stats=counts,control=control[1] if control else None)),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    run(*argv[1:])
