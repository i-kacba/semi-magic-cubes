#!/usr/bin/env python3
"""Align four crossed cube arms and vary the common pivot."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import lcm
from pathlib import Path
from sys import argv, set_int_max_str_digits

from cypari2 import Pari
from WitnessBandCosets import certificate, division, read_bands
from WitnessCubeClassJoin import cube_root, signature
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import WORDS, add, point
from WitnessMovingGapSlopes import charts
from WitnessMovingHalfBands import OFFSETS, RECORDS, examine, key, mirror, parse_r75
from WitnessOffAxisBandJoin import additive, primitive
from WitnessRationalSupport import witness


def rosters(r75, r79, r76):
    old_gaps = parse_r75(r75)
    old_keys = {key(rows) for _, rows in read_bands([r79, r76])}
    near, archive = {}, {}
    for k,line in enumerate(Path("witness_fixed_sum.eight_cube.jsonl").read_text().splitlines(),1):
        g = additive(json.loads(line)["square_roots"])
        archive[k] = tuple(tuple(Q(x) if x is not None else None for x in row) for row in g)
        if k not in RECORDS:
            continue
        for axis,(full, cols, marks, _) in enumerate(charts(primitive(g))):
            H0 = full[0][cols[2]]**3-full[0][cols[0]]**3
            for c,i in product(range(3), range(len(OFFSETS))):
                rows = mirror(marks, c, OFFSETS[i])
                if rows is None:
                    continue
                for j,w in enumerate(WORDS):
                    hit = examine(rows, w, old_keys, old_gaps, H0, Counter())
                    if hit is None:
                        continue
                    p,q,r = rows
                    t,u = hit[2]
                    near[k,axis,c,i,j] = ((*p,t),(*q,u),(*r,None))
    assert len(near)==48
    return near,archive


def crosses(g):
    for i,j in product(range(3),repeat=2):
        ii = [v for v in range(3) if v != i]
        jj = [v for v in range(3) if v != j]
        arms = tuple(g[i][b] for b in jj)+tuple(g[a][j] for a in ii)
        if None not in arms:
            corners = tuple(tuple(g[a][b] for a in ii) for b in jj)
            yield (i,j),arms,g[i][j],corners


def cross_key(arms):
    s = sorted(arms)
    return tuple(v/s[0] for v in s[1:])


def table(arms, pivot):
    a,b,c,d = (x**3 for x in arms)
    return ((pivot,a,b),(c,a+c-pivot,b+c-pivot),(d,a+d-pivot,b+d-pivot))


def verify(arms, pivot):
    values = table(arms, pivot)
    ns = tuple(v for row in values for v in row)
    if min(ns)<=0 or len(set(ns))!=9:
        return None
    placed = square(values)
    assert len(set(map(sum, (*placed,*zip(*placed)))))==1
    roots = tuple(tuple(cube_root(v) for v in row) for row in values)
    k = sum(x is not None for row in roots for x in row)
    if k==9:
        witness(square(roots))
    missing = next((i,j) for i,j in product(range(3),repeat=2) if roots[i][j] is None)
    return k,missing


def cross_scan(near, archive):
    sources = defaultdict(list)
    for k,g in near.items():
        for pos,arms,p,corners in crosses(g):
            sources[cross_key(arms)].append((k,pos,arms,p,corners))
    stats = Counter(source_crosses=sum(map(len,sources.values())), keys=len(sources))
    tested = set()
    for dk,g in (*near.items(),*archive.items()):
        known = {x for line in g for x in line if x is not None}
        for dp,other,_,_ in crosses(g):
            for k,pos,arms,root,corners in sources.get(cross_key(other),()):
                if dk==k:
                    continue
                stats["alignments"] += 1
                scale = min(arms)/min(other)
                old = root**3 if root is not None else arms[0]**3+arms[2]**3-corners[0][0]**3
                for v in known-set(other):
                    value = (scale*v)**3
                    for pivot in {value, *(a**3+b**3-value for a,b in product(arms[:2],arms[2:]))}:
                        word = k,pos,pivot
                        if word in tested:
                            continue
                        tested.add(word)
                        if pivot==old:
                            stats["old_pivots"] += 1
                            continue
                        stats["new_pivots"] += 1
                        hits = verify(arms,pivot)
                        if hits is not None:
                            stats[f"positive_{hits[0]}"] += 1
    return stats,sources


def label_gap(a,b):
    D = b**3-a**3
    return D,signature(D.numerator*D.denominator**2)


def good_query(cross):
    k,pos,arms,root,corners = cross
    if root is None:
        return
    for axis in (0,1):
        a,b,c,d = arms if axis==0 else (*arms[2:],*arms[:2])
        edges = corners if axis==0 else tuple(zip(*corners))
        if c>d:
            c,d = d,c
            edges = tuple(e[::-1] for e in edges)
        for i,E in enumerate(edges):
            if None not in E:
                yield (k,pos,axis),(a,b,c,d),root,E


def indep(D, pairs):
    L = lcm(*(x.denominator for p in pairs for x in p))
    d = D*L**3
    return certificate(d, *(point(d,*(x*L for x in pair)) for pair in pairs))


def gap_scan(near, archive, sources):
    queries = defaultdict(list)
    for group in sources.values():
        for cross in group:
            for loc,arms,root,E in good_query(cross):
                D,s = label_gap(*arms[2:])
                queries[s].append((loc,arms,root,E,D))
    donors = defaultdict(dict)
    for k,g in (*archive.items(),*near.items()):
        known = sorted({x for line in g for x in line if x is not None})
        for u,v in combinations(known,2):
            D,s = label_gap(u,v)
            if s in queries:
                donors[s].setdefault((u,v),(D,k))
    stats = Counter(queries=sum(map(len,queries.values())), signature_keys=len(queries))
    best = None
    tested = set()
    trials = []

    def try_pair(loc,arms,root,E,D,S,source):
        nonlocal best
        if S in (E,arms[2:]):
            return
        stats["new_pair_labels"] += 1
        for side in (0,1):
            pivot = arms[side]**3+arms[2]**3-S[0]**3
            if (loc,pivot) in tested:
                continue
            tested.add((loc,pivot))
            if pivot==root**3:
                stats["old_pivots"] += 1
                continue
            stats["new_pivots"] += 1
            result = verify(arms,pivot)
            if result is None:
                continue
            hits,missing = result
            trials.append(dict(arms=list(map(str,arms)),pivot=str(pivot),missing=missing))
            stats[f"positive_{hits}"] += 1
            size = max(max(x.numerator.bit_length(), x.denominator.bit_length()) for x in (*arms,*S))
            if best is not None and (hits,-size)<=(best[0],-best[1]):
                continue
            cert = indep(D,(arms[2:],E,S))
            if cert is not None:
                best = (hits,size,dict(loc=loc,side=side,source=source,arms=list(map(str,arms)),
                        mark=list(map(str,E)), donor=list(map(str,S)), pivot=str(pivot), cubes=hits,
                        old_pivot_root=str(root),
                        certificate=cert))

    for s,qs in queries.items():
        for loc,arms,root,E,D in qs:
            for (u,v),(d,source) in donors[s].items():
                scale = cube_root(D/d)
                if scale is not None:
                    stats["scaled_pairs"] += 1
                    try_pair(loc,arms,root,E,D,(scale*u,scale*v),source)
    if best is None:
        pari = Pari()
        selected = sorted((q for qs in queries.values() for q in qs),
                          key=lambda q:max(x.numerator.bit_length()+x.denominator.bit_length()
                                           for x in (*q[1],*q[3])))
        seen = set()
        for loc,arms,root,E,D in selected:
            P,Q2 = arms[2:],E
            key = D,P,Q2
            if key in seen:
                continue
            seen.add(key)
            L = lcm(*(x.denominator for p in (P,Q2) for x in p))
            d = D*L**3
            points = tuple(point(d,*(x*L for x in p)) for p in (P,Q2))
            stats["division_targets"] += 1
            for T in division(d,add(*points),2,pari):
                X,Y = T
                S = ((-Y-36*d)/(6*X*L),(36*d-Y)/(6*X*L))
                if min(S)>0:
                    try_pair(loc,arms,root,E,D,S,"half")
            if len(seen)==20:
                break
    return stats,best[2] if best else None,trials


if __name__ == "__main__":
    set_int_max_str_digits(0)
    near,archive = rosters(*argv[1:])
    stats,sources = cross_scan(near,archive)
    print(json.dumps(dict(mode="cross",sources=len(near),archive=len(archive),stats=stats)),flush=True)
    stats,control,trials = gap_scan(near,archive,sources)
    print(json.dumps(dict(mode="gap",stats=stats,control=control)),flush=True)
    for candidate in trials:
        print(json.dumps(dict(mode="trial",**candidate)),flush=True)
