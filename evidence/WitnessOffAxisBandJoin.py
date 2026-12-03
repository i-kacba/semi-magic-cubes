#!/usr/bin/env python3
"""Paste a scaled off-axis triple of cube roots onto two complete rows."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessCrossAssembly import ordered, transpose
from WitnessCubeClassJoin import cube_root, signature
from WitnessGapJoin import square
from WitnessRationalSupport import witness


def additive(g):
    return tuple(tuple(g[(r-c+1)%3][(r+c)%3] for c in range(3)) for r in range(3))


def primitive(g):
    g = ordered(g)
    roots = [x for row in g for x in row if x is not None]
    d = lcm(*(x.denominator for x in roots))
    content = gcd(*(int(x*d) for x in roots))
    P = tuple(tuple(int(x*d)//content if x is not None else 0 for x in row) for row in g)
    return min(P, transpose(P))


def inputs(r69, r70):
    seen = set()
    with Path("witness_fixed_sum.eight_cube.jsonl").open() as source:
        for index, line in enumerate(source, 1):
            g = primitive(additive(json.loads(line)["square_roots"]))
            if g in seen:
                continue
            seen.add(g)
            yield f"archive-{index}", g
            if len(seen)==18:
                break
    r69_control = [x for line in Path(r69).read_text().splitlines()
                   if (x:=json.loads(line)).get("mode")=="control"][0]
    r70_controls = json.loads(Path(r70).read_text().splitlines()[-1])["matched_hole_control"]["controls"]
    for name, grid in zip(("R69","R70-first","R70-second"),
                          (r69_control,*r70_controls), strict=True):
        g = primitive(grid["roots"])
        assert g not in seen
        seen.add(g)
        yield name, g


def bands(g):
    for rows in (g, transpose(g)):
        first, second = [tuple(map(Q,line)) for line in rows if all(line)]
        assert all(first[i+1]**3-first[i]**3==second[i+1]**3-second[i]**3 for i in range(2))
        yield first, second


def triples(g):
    marks = sorted((Q(x),i,j) for i,row in enumerate(g) for j,x in enumerate(row) if x)
    for p,q,r in combinations(marks,3):
        if p[1]==q[1]==r[1] or p[2]==q[2]==r[2]:
            continue
        yield p[0],q[0],r[0]


def gap(t,i,j):
    return t[j]**3 - t[i]**3


def shape(t):
    return gap(t,0,1)/gap(t,0,2)


def key(d):
    assert d>0
    return signature(d.numerator*d.denominator**2)


def valuation(n,p):
    k = 0
    while n%p==0:
        n //= p
        k += 1
    return k


def rank_three_minor(g):
    lo, hi = (1,0,0), (2,2,1)
    ns = []
    for i,j in product(range(3),repeat=2):
        a,b,c,d = g[lo[i]][lo[j]],g[lo[i]][hi[j]],g[hi[i]][lo[j]],g[hi[i]][hi[j]]
        ratio = a*d/(b*c)
        ns.append(ratio.numerator**3+2*ratio.denominator**3)
    basis = []
    rows = []
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79):
        row = [valuation(n,p)%3 for n in ns]
        original = row
        for j,r in basis:
            row = [(x-row[j]*y)%3 for x,y in zip(row,r,strict=True)]
        if any(row):
            j = next(i for i,x in enumerate(row) if x)
            basis.append((j,[(row[j]*x)%3 for x in row]))
            rows.append((p,original))
        if len(basis)==3:
            columns = [j for j,_ in basis]
            return dict(primes=[p for p,_ in rows], cells=[divmod(j,3) for j in columns],
                        minor=[[r[j] for j in columns] for _,r in rows])


def search(data):
    indexed = {}
    stats = Counter()
    control = None
    for name,g in data:
        indexed[name] = [
            (t,shape(t),[(key(d),d) for i,j in ((0,1),(0,2),(1,2)) if (d:=gap(t,i,j))>0])
            for t in triples(g)]
        assert len(indexed[name])==52
    band_sizes = []
    for source,g in data:
        per = Counter()
        for first,second in bands(g):
            band_shape = shape(first)
            band_keys = [(key(d),d) for i,j in ((0,1),(0,2),(1,2)) if (d:=gap(first,i,j))>0]
            for donor,items in indexed.items():
                if donor==source:
                    continue
                for roots, donor_shape, keys in items:
                    per["triple_labels"]+=1
                    if donor_shape==band_shape:
                        per["shape_matches"]+=1
                    for (left,d), (right,e) in zip(band_keys,keys,strict=True):
                        if left!=right:
                            continue
                        per["local_matches"]+=1
                        s=cube_root(d/e)
                        if s is None:
                            continue
                        per["aligned_gap"]+=1
                        third = tuple(s*x for x in roots)
                        G = first,second,third
                        if len(set(first+second+third))!=9:
                            per["repeated"]+=1
                            continue
                        per["nine_distinct"]+=1
                        if gap(first,0,1)==gap(third,0,1) and gap(first,0,2)==gap(third,0,2):
                            witness(square(G))
                        P = tuple(sorted(G))
                        if all(P[0][j]<P[1][j]<P[2][j] for j in range(3)):
                            per["ordered"]+=1
                            minor = rank_three_minor(P)
                            if minor is not None:
                                per["nonplane"]+=1
                                if control is None:
                                    control = dict(source=source, donor=donor, scale=str(s),
                                        tested_roots=[[str(x) for x in row] for row in G],
                                        ordered_roots=[[str(x) for x in row] for row in P],
                                        defects=[str(gap(first,0,j)-gap(third,0,j)) for j in (1,2)],
                                        **minor)
        stats.update(per)
        band_sizes.append(dict(source=source, counts=per))
    print(json.dumps(dict(total=stats, sources=band_sizes), sort_keys=True), flush=True)
    if control is not None:
        print(json.dumps(dict(control=control),sort_keys=True),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    data = list(inputs(argv[1],argv[2]))
    assert len(data)==21
    print(json.dumps(dict(inputs=[dict(name=n,roots=[[str(x) for x in r] for r in g])
                                  for n,g in data])), flush=True)
    search(data)
