#!/usr/bin/env python3
"""Extend selected three-point R46 classes by mixed doubled chords."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import isqrt
from pathlib import Path
from sys import set_int_max_str_digits

from modular_sieve import add as mordell_add, mordell_point
from WitnessAnchoredOrbit import source_lines, tangent
from WitnessCubeClassJoin import add, align, cube_root, from_grid, marked_grids, reflect
from WitnessCubeClassJoinEmit import make_marks
from WitnessGapJoin import square
from WitnessRationalSupport import witness


GAPS = (6095719,170548651,336080323,3667829977,6555383497,7090993819,
        10184069161,10446785713,17192494459,23349002131)


def marked_classes():
    lines = list(source_lines()) + [line for _,grid in marked_grids() for line in from_grid(grid)]
    marks = list(make_marks(lines))
    for line in Path('WitnessCubeClassJoin.groups.jsonl').read_text().splitlines():
        group = json.loads(line)
        D = int(group['gap'])
        if D not in GAPS:
            continue
        members = group['members']
        assert all(i >= 289 for i,_ in members)
        entries = []
        for i,s in members:
            lo,hi,z = marks[i]
            scale = Q(s)
            entries.append(((hi*scale,lo*scale),None if z is None else z*scale))
        yield D,entries


def rank_mark(D, points):
    """Find two independent reductions in the quotient by doubling."""
    assert D % 2 == 1
    marks = [mordell_point(D,x,y) for y,x in points]
    for p in range(7,400,6):
        if D % p == 0 or any(p % k == 0 for k in range(2,isqrt(p)+1)):
            continue
        squares = defaultdict(list)
        for y in range(p):
            squares[y*y%p].append(y)
        C = -432*D*D % p
        group = [(x,y) for x in range(p) for y in squares[(x**3+C)%p]]
        twice = {None} | {mordell_add(P,P,p) for P in group}
        if len(group)+1 != 4*len(twice):
            continue
        reduced = [None if any(q.denominator % p == 0 for q in P)
                   else tuple(q.numerator*pow(q.denominator,-1,p)%p for q in P) for P in marks]
        for i,j in combinations(range(len(points)),2):
            a,b = reduced[i],reduced[j]
            if a not in twice and b not in twice and mordell_add(a,b,p) not in twice:
                return dict(prime=p,indices=[i,j],points=[a,b],size=len(group)+1,doubles=len(twice))


def doubled(P):
    Y,X,C = tangent(*P)
    return (Y/C,X/C) if C else None


def add_finite(P,Q):
    return doubled(P) if P == Q else add(P,Q)


def signed(P):
    return (P,reflect(P)) if P is not None else ()


def earlier(points):
    old = {r for p in points for r in signed(p)}
    for P,Q in combinations(points,2):
        for q in signed(Q):
            old.update(signed(add(P,q)))
    return old


def scan(D, entries):
    P = sorted({point for point,_ in entries})
    assert len(P) == 3
    assert all(y**3-x**3 == D for y,x in P)
    rank = rank_mark(D,P)
    old = earlier(P)
    known = defaultdict(set)
    for (y,x),z in entries:
        if z is not None:
            known[z**3-x**3].add((x,y,z))
    points = {}
    for i,j in permutations(range(len(P)),2):
        double = doubled(P[i])
        for minus,q in enumerate(signed(P[j])):
            R = q if double is None else add_finite(double,q)
            for r in signed(R):
                assert r[0]**3-r[1]**3 == D
                if r not in old:
                    points.setdefault(r,[i,j,bool(minus),r != R])
    stats = Counter(new_signed=len(points))
    lifts = set()
    control = None
    for (y,x), op in sorted(points.items()):
        if min(x,y)<=0:
            continue
        stats['positive_pairs'] += 1
        for e, anchor_rows in sorted(known.items()):
            N = x**3+e
            if N<=0:
                continue
            stats['positive_tests'] += 1
            z = cube_root(N)
            if z is not None:
                lifts.add(tuple(sorted((x,y,z))))
                stats['cubical'] += 1
                continue
            for a,b in combinations(sorted(anchor_rows),2):
                eight = (*a,*b,x,y)
                if min(eight)<=0 or len(set(eight))!=8 or N in {v**3 for v in eight}:
                    continue
                values = square((tuple(t**3 for t in a),tuple(t**3 for t in b),(x**3,y**3,N)))
                assert len(set(map(sum,(*values,*zip(*values)))))==1
                stats['positive_eight'] += 1
                height = max(v.numerator for v in eight)
                if control is None or height<control[0]:
                    control = (height,dict(oper=op,point=[str(y),str(x)],
                         rows=[list(map(str,k)) for k in (a,b)],missing=str(N)))
    known_full = {tuple(sorted(row)) for rows in known.values() for row in rows}
    report = dict(gap=D,marked=[list(map(str,p)) for p in P],rank=rank,stats=stats)
    return report, control, known_full, lifts


def main():
    reports = []
    best = None
    rosters = defaultdict(list)
    for D,entries in marked_classes():
        report, control, known, lifts = scan(D,entries)
        reports.append(report)
        for row in sorted(known):
            old,_,line = align(rosters,row)
            old.add(line)
        for row in sorted(lifts):
            _,new,line = align(rosters,row)
            new.add(line)
        if control is not None and (best is None or control[0]<best[0]):
            best = (control[0],dict(gap=D,**control[1]))
    joins = 0
    for buckets in rosters.values():
        for _,old,new in buckets:
            for rows in combinations(sorted(old|new),3):
                if set(rows)<=old:
                    continue
                G = square(rows)
                values = tuple(tuple(x**3 for x in row) for row in G)
                assert len(set(map(sum,(*values,*zip(*values)))))==1
                joins += 1
                if len(set(sum(G,())))==9 and min(sum(G,()))>0:
                    witness(G)
    print(json.dumps(dict(runs=sorted(reports,key=lambda r:r['gap']),joins=joins,
                          sample=None if best is None else best[1])),flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    main()
