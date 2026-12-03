#!/usr/bin/env python3
"""Move a full marked triple by one gap secant, then take a transverse secant."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from sys import argv, set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessFixedDiagonalGapRatio import MODULI, CUBES
from WitnessFourArmJoin import rosters
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import add, point
from WitnessMovingHalfBands import decode
from WitnessRationalSupport import witness


def inverse(p):
    return -p[1],-p[0]


def secant(D,p,q):
    r = decode(D,add(point(D,*p),point(D,*q)))
    if r is not None:
        x,y = p
        u,v = q
        a,b = r
        assert (v-y)*(b+x)==(u-x)*(a+y)
    return r


def run(*inputs):
    seeds,archive = rosters(*inputs)
    frames = {}
    for label,g in sorted(seeds.items()):
        frames.setdefault(label[:4],(label,tuple(row[:2] for row in g)))
    old = set()
    for g in (*seeds.values(),*archive.values()):
        support = sorted(x for row in g for x in row if x is not None)
        old.add(tuple(x/support[0] for x in support))
    original = {
        (31,0): ((564,1080),(792,1164),(5472,5484)),
        (31,1): ((564,792),(1080,1164),(107,683)),
        (36,0): ((708,2344),(2354,2946),(3812,4080)),
        (36,1): ((708,2354),(2344,2946),(5199,5351)),
    }
    stats = Counter(frames=len(frames))
    best = None
    for (record,axis,center,offset),(label,rows) in frames.items():
        marks = tuple(tuple(map(Q,row)) for row in original[record,axis])
        D = rows[0][1]**3-rows[0][0]**3
        for i,j,doubled in product(range(3),range(3),(False,True)):
            if i==j:
                continue
            stats["translation_labels"] += 1
            stats["labels"] += 12
            T = secant(D,marks[i],inverse(marks[j]))
            if T is not None and doubled:
                T = secant(D,T,T)
            if T is None:
                stats["translation_pole"] += 1
                continue
            new = tuple(secant(D,row,T) for row in rows)
            if None in new or any(x<=0 for row in new for x in row):
                stats["nonpositive_translation"] += 1
                continue
            if len({x for row in new for x in row})!=6 or any(p in rows for p in new):
                stats["old_or_repeated_translation"] += 1
                continue
            P,Q2,R = (point(D,*row) for row in new)
            assert add(P,Q2)==add(R,R)
            stats["new_translations"] += 1
            for r,s in combinations(range(3),2):
                k = 3-r-s
                a,b = new[r]
                d,e = new[s]
                G = d**3-a**3
                for negL,negR in product((False,True),repeat=2):
                    p,q = (a,d),(b,e)
                    p = inverse(p) if negL else p
                    q = inverse(q) if negR else q
                    pair = secant(G,p,q)
                    if pair is None:
                        stats["column_pole"] += 1
                        continue
                    u,v = pair
                    x,y = new[k]
                    W = u**3+x**3-a**3
                    roots = ((a,b,u),(d,e,v),(x,y,None))
                    known = [z for r0 in roots for z in r0 if z is not None]
                    if min(*known,W)<=0 or len(set(known))!=8 or W in {z**3 for z in known}:
                        stats["inadmissible_column"] += 1
                        continue
                    stats["positive_eight"] += 1
                    values = square(((a**3,b**3,u**3),(d**3,e**3,v**3),(x**3,y**3,W)))
                    assert len({sum(r0) for r0 in (*values,*zip(*values))})==1
                    z = cube_root(W)
                    if z is not None:
                        witness(square((roots[0],roots[1],(x,y,z))))
                    support = sorted(known)
                    if tuple(z/support[0] for z in support) in old:
                        stats["old_support"] += 1
                        continue
                    stats["new_support"] += 1
                    p = next((p for p in MODULI if W.numerator%p not in CUBES[p] or
                              W.denominator%p not in CUBES[p]),None)
                    size = max(max(z.numerator.bit_length(),z.denominator.bit_length()) for z in known)
                    if best is None or size<best[0]:
                        best = (size,dict(label=label,shift=[i,j,doubled],column=[r,s,negL,negR],
                                          roots=[[None if z is None else str(z) for z in r0] for r0 in roots],
                                          ninth=str(W),failed_modulus=p))
    print(json.dumps(dict(stats=stats,control=best[1] if best else None)),flush=True)


if __name__=="__main__":
    set_int_max_str_digits(0)
    run(*argv[1:])
