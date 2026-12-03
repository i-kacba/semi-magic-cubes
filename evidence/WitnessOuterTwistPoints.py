#!/usr/bin/env python3
"""Find new outer-gap points on the larger orthogonal twist of R88 tables."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd,lcm
from sys import argv,set_int_max_str_digits
import json

from WitnessBandCosets import certificate
from WitnessCubeClassJoin import cube_root,signature
from WitnessFourArmJoin import rosters
from WitnessMovingHalfBands import decode
from WitnessTranslatedHalfSecants import inverse,secant
from WitnessMovingEdgeTwists import point
from WitnessGapJoin import square
from WitnessRationalSupport import witness


def support(g):
    r = sorted(x for row in g for x in row if x is not None)
    return tuple(x/r[0] for x in r)


def rebuild(seeds,archive):
    frames = {}
    for label,g in sorted(seeds.items()):
        frames.setdefault(label[:4],(label,tuple(row[:2] for row in g)))
    old = {support(g) for g in (*seeds.values(),*archive.values())}
    marks0 = {
        (31,0): ((564,1080),(792,1164),(5472,5484)),
        (31,1): ((564,792),(1080,1164),(107,683)),
        (36,0): ((708,2344),(2354,2946),(3812,4080)),
        (36,1): ((708,2354),(2344,2946),(5199,5351)),
    }
    for (record,axis,center,offset),(label,rows) in frames.items():
        marks = tuple(tuple(map(Q,row)) for row in marks0[record,axis])
        D = rows[0][1]**3-rows[0][0]**3
        for i,j,doubled in product(range(3),range(3),(False,True)):
            if i==j:
                continue
            T = secant(D,marks[i],inverse(marks[j]))
            if T is not None and doubled:
                T = secant(D,T,T)
            if T is None:
                continue
            new = tuple(secant(D,row,T) for row in rows)
            if None in new or any(x<=0 for row in new for x in row):
                continue
            if len({x for row in new for x in row})!=6 or any(p in rows for p in new):
                continue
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
                        continue
                    u,v = pair
                    x,y = new[k]
                    W = u**3+x**3-a**3
                    grid = ((a,b,u),(d,e,v),(x,y,None))
                    known = [z for r0 in grid for z in r0 if z is not None]
                    if min(*known,W)<=0 or len(set(known))!=8 or W in {z**3 for z in known}:
                        continue
                    if support(grid) not in old:
                        yield (label,(i,j,doubled),(r,s,negL,negR)),grid


def order(rows):
    full = sorted(tuple(sorted(r)) for r in rows if None not in r)
    return tuple(full)


def band_axes(grid):
    for rows in (grid,tuple(zip(*grid))):
        b = order(rows)
        D = b[0][2]**3-b[0][0]**3
        assert D==b[1][2]**3-b[1][0]**3
        yield D,b


def integral_band(rows):
    T = lcm(*(x.denominator for r in rows for x in r))
    G = gcd(*(int(x*T) for r in rows for x in r))
    return tuple(tuple(Q(x*T/G) for x in r) for r in rows)


def gapkey(D):
    return signature(D.numerator*D.denominator**2)


def frames(seeds,archive):
    seen = set()
    for label,g in rebuild(seeds,archive):
        opts = tuple(band_axes(g))
        axis = int(opts[1][0]>opts[0][0])
        b = integral_band(opts[axis][1])
        if b in seen:
            continue
        seen.add(b)
        D = b[0][2]**3-b[0][0]**3
        J = b[0][1]**3-b[0][0]**3
        yield dict(label=label,axis=axis,rows=b,D=D,J=J)


def donor_pairs(archives,queries):
    results = defaultdict(set)
    seen=set()
    for g in archives:
        for a,b in combinations(sorted(x for r in g for x in r if x is not None),2):
            if (a,b) in seen or a==b:
                continue
            seen.add((a,b))
            d = b**3-a**3
            k = gapkey(d)
            for D in queries.get(k,()):
                s = cube_root(D/d)
                if s is not None:
                    results[D].add((a*s,b*s))
    return results


def assess(f,S,stats):
    D,J,rows = (f[k] for k in ("D","J","rows"))
    a,b=S
    W=a**3+J
    vals = tuple(tuple(x**3 for x in r) for r in rows)+((a**3,W,b**3),)
    values = tuple(x for r in vals for x in r)
    if min(values)<=0 or len(set(values))!=9:
        return
    stats["eligible"] += 1
    grid=square(vals)
    assert len(set(map(sum,(*grid,*zip(*grid)))))==1
    t=cube_root(W)
    if t is not None:
        witness(square((*rows,(a,t,b))))
    return W


def main(*paths):
    set_int_max_str_digits(0)
    seeds,archive=rosters(*paths)
    selected=sorted(frames(seeds,archive),key=lambda f:f["D"])
    queries=defaultdict(set)
    for f in selected:
        queries[gapkey(f["D"])].add(f["D"])
    pairs=donor_pairs((*archive.values(),*seeds.values()),queries)
    for i,f in enumerate(selected):
        D,J,rows=(f[k] for k in ("D","J","rows"))
        base=tuple((r[0],r[2]) for r in rows)
        hits=[]
        stats=Counter()
        for S in sorted(pairs.get(D,())):
            if S in base:
                continue
            stats["extra"]+=1
            L=lcm(*(x.denominator for x in S))
            DL=D*L**3
            vals=[point(DL,*(x*L for x in p)) for p in (*base,S)]
            cert=certificate(DL,*vals)
            if cert is not None:
                W=assess(f,S,stats)
                hits.append(dict(pair=list(map(str,S)),certificate=cert,
                                 forced=None if W is None else str(W),scale=L))
        print(json.dumps(dict(k=i,label=f["label"],axis=f["axis"],D=str(D),J=str(J),
                              rows=[[str(x) for x in r] for r in rows],stats=stats,hits=hits)),flush=True)


if __name__=="__main__":
    main(*argv[1:])
