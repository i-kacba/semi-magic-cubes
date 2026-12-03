#!/usr/bin/env python3
"""Transpose the R47 eight-cell extensions and try every gap placement."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import add, cube_root, inputs, reflect, signature
from WitnessCubeClassJoinEmit import make_marks
from WitnessGapJoin import square
from WitnessMixedDoubles import add_finite, doubled, earlier, marked_classes, signed
from WitnessRationalSupport import witness


PLACEMENTS = ((0,1,2),(0,2,1),(1,2,0))


def r47_strips():
    for D, entries in marked_classes():
        points = sorted({p for p,_ in entries})
        old = earlier(points)
        candidates = set()
        for p,q in permutations(points,2):
            d = doubled(p)
            for u in signed(q):
                candidates.update(signed(u if d is None else add_finite(d,u)))
        known = defaultdict(set)
        for (y,x),z in entries:
            if z is not None:
                known[z**3-x**3].add((x,y,z))
        for y,x in sorted(candidates-old):
            if min(x,y)<=0:
                continue
            for e, rows in sorted(known.items()):
                missing = x**3+e
                if missing<=0:
                    continue
                for a,b in combinations(sorted(rows),2):
                    eight = (*a,*b,x,y)
                    if min(eight)>0 and len(set(eight))==8 and missing not in {z**3 for z in eight}:
                        yield D, (a[0],b[0],x),(a[1],b[1],y),(a[2],b[2]),missing


def catalogue():
    lines = [row for _,row in inputs()]
    marks = list(make_marks(lines))
    groups = {}
    for line in Path('WitnessCubeClassJoin.groups.jsonl').read_text().splitlines():
        rec = json.loads(line)
        d = int(rec['gap'])
        pool = {(Q(s)*marks[n][1],Q(s)*marks[n][0]) for n,s in rec['members']}
        groups[signature(d)]=(d,pool)
    return groups, marks


def roster(groups,d):
    key = signature(d.numerator*d.denominator**2)
    if key not in groups:
        return set()
    D,P = groups[key]
    scale = cube_root(d/D)
    if scale is None:
        return set()
    return {(scale*y,scale*x) for y,x in P}


def canon(row):
    a,b,c = sorted(row)
    h,k = b**3-a**3,c**3-a**3
    return k/h,signature(h.numerator*h.denominator**2)


def check_strip(stats, groups, source, first, second, prior, missing):
    control = None
    for u,v,k in PLACEMENTS:
        i,j = (u,v) if first[u]<first[v] else (v,u)
        a,b = (first[j],first[i]),(second[j],second[i])
        d = a[0]**3-a[1]**3
        e = first[k]**3-a[1]**3
        assert b[0]**3-b[1]**3==d and second[k]**3-b[1]**3==e
        known = roster(groups,d)
        stats['placements']+=1
        stats['catalogue_matches']+=bool(known)
        stats['catalogue_points']+=len(known-{a,b})
        points = known|{a,b}
        old = {(prior[1],prior[0])} if (i,j)==(0,1) else set()
        results = set(known)
        for P,R in combinations(sorted(points),2):
            if {P,R}.isdisjoint({a,b}):
                continue
            for Q in (R,reflect(R)):
                results.update(signed(add(P,Q)))
        results -= old|{a,b}
        stats['new_positive'] += sum(min(p)>0 for p in results)
        for y,x in sorted(results):
            if min(x,y)<=0:
                continue
            assert y**3-x**3==d
            N = x**3+e
            if N<=0:
                continue
            stats['tests']+=1
            z = cube_root(N)
            r = [None]*3
            r[i],r[j],r[k] = x,y,z
            if z is not None:
                stats['cubical']+=1
                if len({*first,*second,*r})==9:
                    witness(square((first,second,tuple(r))))
                continue
            if k==2:
                continue
            eight = (*first,*second,x,y)
            if len(set(eight))!=8 or N in {q**3 for q in eight}:
                continue
            # For this control, keep the full transposed lines and move the hole.
            V = [None]*3
            V[i],V[j],V[k] = x**3,y**3,N
            g = square((tuple(t**3 for t in first),tuple(t**3 for t in second),tuple(V)))
            assert len(set(map(sum,(*g,*zip(*g)))))==1
            stats['moved_hole_eight']+=1
            cost = max(q.numerator.bit_length()+q.denominator.bit_length() for q in eight)
            if control is None or cost<control[0]:
                control = (cost,dict(source=source,first=list(map(str,first)),
                           second=list(map(str,second)),prior=list(map(str,prior)),
                           old_missing=str(missing),columns=[i,j,k],point=[str(y),str(x)],
                           missing=str(N)))
    return control


def run():
    groups, marks = catalogue()
    source_lines = {(x,y,z) for x,y,z in marks if z is not None}
    by_shape = {canon(row) for row in source_lines}
    strips = list(r47_strips())
    assert len(strips)==43
    stats = Counter()
    shapes = {canon(a) for _,a,_,_,_ in strips}
    best = None
    for s,a,b,c,N in strips:
        control = check_strip(stats,groups,s,a,b,c,N)
        if control is not None and (best is None or control[0]<best[0]):
            best = control
    print(json.dumps(dict(strips=len(strips),shapes=len(shapes),catalogue_shapes=len(shapes&by_shape),
                          groups=len(groups),stats=stats,sample=None if best is None else best[1])),flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    run()
