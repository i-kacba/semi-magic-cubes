#!/usr/bin/env python3
"""Center cubical crosses and invert an interior-to-pivot cube-root ratio."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import chain, combinations, product
from math import gcd, isqrt
from pathlib import Path
from sys import argv

from WitnessFermatCycle import cube_root
from WitnessMovingEdgeTwists import add, multiple, point
from WitnessMovingHalfBands import decode
from WitnessRationalSupport import witness

ARCHIVE = Path("witness_fixed_sum.eight_cube.jsonl")


def emit(**data):
    print(json.dumps(data),flush=True)


def saved_crosses():
    by_sum = defaultdict(set)
    for record in map(json.loads,ARCHIVE.read_text().splitlines()):
        g = record["square_roots"]
        for row in (*g,*zip(*g)):
            if None not in row:
                by_sum[sum(x**3 for x in row)].add(tuple(sorted(row)))
    for S,rows in sorted(by_sum.items()):
        stars = defaultdict(set)
        for row in rows:
            for x in row:
                stars[x].add(tuple(y for y in row if y!=x))
        for x, arms in sorted(stars.items()):
            for p,q in combinations(sorted(arms),2):
                if len({x,*p,*q})==5:
                    yield S,x,p,q


def centered_grid(t, p, q):
    a,b = (x**3 for x in p)
    c,d = (x**3 for x in q)
    L = a+b
    assert L==c+d
    center = (L+t)/3
    if t==center:
        return None
    return tuple(tuple(center+(x-center)*(y-center)/(t-center) for x in (t,a,b))
                 for y in (t,c,d))


def verify(t,p,q):
    g=centered_grid(t,p,q)
    if g is None:
        return None
    flat=list(chain.from_iterable(g))
    if min(flat)<=0 or len(set(flat))!=9:
        return None
    S=t+sum(y**3 for y in p)
    assert all(sum(line)==S for line in (*g,*zip(*g)))
    roots=tuple(tuple(cube_root(v) for v in row) for row in g)
    if all(r is not None for row in roots for r in row):
        witness(roots)
    hits=sum(r is not None for row in roots for r in row)
    return hits,dict(pivot=str(t), arms=[list(map(str,p)),list(map(str,q))],
                     center=str(S/3), values=[list(map(str,row)) for row in g],
                     roots=[[None if r is None else str(r) for r in row] for row in roots])


def io():
    tally=Counter()
    pairs=set()
    best=None
    for _,x,p,q in saved_crosses():
        tally["crosses"]+=1
        g=gcd(*p,*q)
        pairs.add((tuple(y//g for y in p),tuple(y//g for y in q)))
        hit=verify(Q(x)**3,tuple(map(Q,p)),tuple(map(Q,q)))
        if hit is None:
            continue
        hits,data=hit
        tally[hits]+=1
        if best is None or hits>best[0]:
            best=hits,data
    rosters=sorted(pairs,key=lambda pair:(max(*pair[0],*pair[1]),pair))[:8]
    emit(stage="cross_pilot",tally=tally,control=best,roster=rosters)
    return rosters


def sqrt(n):
    if n<0:
        return None
    a,b=isqrt(n.numerator),isqrt(n.denominator)
    return Q(a,b) if Q(a,b)**2==n else None


def roots(a,b,c):
    if a==0:
        return [] if b==0 else [-c/b]
    d=sqrt(b*b-4*a*c)
    if d is None:
        return []
    return sorted({(-b-d)/(2*a),(-b+d)/(2*a)})


def inverse(roster):
    ratios=[Q(m,n) for n,m in product(range(1,17),repeat=2) if gcd(m,n)==1 and m!=n and n<4*m and m<4*n]
    tally=Counter()
    best=None
    for (p0,q0),q,i,j in product(roster,ratios,range(2),range(2)):
        p,q0=tuple(map(Q,p0)),tuple(map(Q,q0))
        pp=p if i==0 else p[::-1]
        qq=q0 if j==0 else q0[::-1]
        U,V=pp[0]**3,qq[0]**3
        L=p[0]**3+p[1]**3
        coeff=(1-2*q**3,L-U-V+q**3*L,3*U*V-L*(U+V))
        tally["quadratics"]+=1
        for t in roots(*coeff):
            tally["rational_roots"]+=1
            if t<=0:
                continue
            tally["positive_roots"]+=1
            if cube_root(t) is None:
                continue
            tally["cubical_pivots"]+=1
            if 2*t==L:
                continue
            trial=verify(t,pp,qq)
            if trial is None:
                continue
            hits,data=trial
            data["root_ratio"]=str(q)
            tally[hits]+=1
            if best is None or hits>best[0]:
                best=hits,data
    emit(stage="inverse",ratio_labels=len(ratios),tally=tally,control=best)


def determinant(g):
    (a,b,c),(d,e,f),(u,v,w)=g
    return a*(e*w-f*v)-b*(d*w-f*u)+c*(d*v-e*u)


def arranged(g):
    i,j = next((i,j) for i,j in product(range(3),repeat=2) if g[i][j] is None)
    rr = [a for a in range(3) if a!=i]+[i]
    cc = [b for b in range(3) if b!=j]+[j]
    table = tuple(tuple(g[a][b] for b in cc) for a in rr)
    if table[0][1]>table[1][0]:
        table=tuple(zip(*table))
    return table


def selected():
    ranked=[]
    all_support=set()
    for i,record in enumerate(map(json.loads,ARCHIVE.read_text().splitlines()),1):
        table = arranged(record["square_roots"])
        g = tuple(tuple(x**3 if x is not None else int(record["corner"]) for x in r) for r in table)
        total=int(record["S"])
        assert all(sum(r)==total for r in (*g,*zip(*g)))
        supp=normalize(chain.from_iterable(table))
        all_support.add(supp)
        ranked.append((Q(abs(determinant(g)),total**3),i,table,supp))
    seen=set()
    for diff,i,table,supp in sorted(ranked):
        if supp in seen:
            continue
        seen.add(supp)
        yield i,table,diff,all_support
        if len(seen)==3:
            break


def normalize(xs):
    values=sorted(Q(x) for x in xs if x is not None)
    return tuple(x/values[0] for x in values)


def interior_moves():
    words=((1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1),(2,-1),(-1,2),(1,1),(-1,-1))
    for i,table,diff,old in selected():
        (p,a,b),(c,x,y),(d,z,_)=tuple(tuple(Q(u) if u is not None else None for u in row) for row in table)
        S=p**3+a**3+b**3
        gap=c**3-a**3
        P,Q2,R=(point(gap,*m) for m in ((a,c),(d,b),(y,z)))
        tally=Counter()
        best=None
        for n,j in words:
            tally["labels"]+=1
            q=decode(gap,add(R,add(multiple(P,n),multiple(Q2,j))))
            if q is None:
                continue
            Y,Z=q
            W=S-c**3-Y**3
            F=W+a**3-d**3
            assert W==S-a**3-Z**3
            g=((p**3,a**3,b**3),(c**3,W,Y**3),(d**3,Z**3,F))
            vals=list(chain.from_iterable(g))
            if min(vals)<=0 or len(set(vals))!=9:
                continue
            assert all(sum(row)==S for row in (*g,*zip(*g)))
            r,s=cube_root(W),cube_root(F)
            roots0=((p,a,b),(c,r,Y),(d,Z,s))
            if r is not None and s is not None:
                witness(roots0)
            hits=7+(r is not None)+(s is not None)
            tally[hits]+=1
            if normalize(chain.from_iterable(roots0)) in old:
                tally["old_support"]+=1
                continue
            size=max(u.numerator.bit_length()+u.denominator.bit_length() for u in vals)
            if best is None or (-hits,size)<best[0]:
                best=(-hits,size,dict(word=[n,j],interior_pair=list(map(str,q)),
                                     forced=[str(W),str(F)],det_quotient=str(determinant(g)/S**3)))
        emit(stage="interior_moves",record=i,seed=table,relative_det=str(diff),tally=tally,
             control=best[2] if best else None)


if __name__=="__main__":
    if len(argv)>1 and argv[1]=="moves":
        interior_moves()
    else:
        inverse(io())
        interior_moves()
