#!/usr/bin/env python3
"""Lift finite score profiles using catalogue axes and two R48 markings."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
from sys import set_int_max_str_digits

from modular_sieve import add as mordell_add
from WitnessCubeClassJoin import cube_root, inputs
from WitnessGapJoin import square
from WitnessRationalSupport import witness
from WitnessReverseHole import r47_strips


MAX_MULTIPLE = 16
MAX_AXIS_DEN = 64


def quotient(x,y,m=Q(2),n=Q(2)):
    return (1/x,1/n,y/(m*x),1/(m*n))


def factors(shape):
    L,M,N,P = (1-v**3 for v in shape)
    assert L*P == M*N
    return L,M,N/L


def catalogue():
    rows = {tuple(sorted(map(Q,r))) for _,r in inputs() if len(r)==3}
    for _,a,b,_,_ in r47_strips():
        rows.update((tuple(sorted(a)),tuple(sorted(b))))
    lines = defaultdict(set)
    for a,b,c in rows:
        if not 0<a<b<c:
            continue
        u,v = 1-(a/b)**3,1-(a/c)**3
        lines[v/u].add(u)
    return lines, len(rows)


def lift(shape,t,stats):
    L,M,k = factors(shape)
    A = (1-t,1-k*t,1-L/t,1-M/t)
    if min(A)<=0:
        return
    stats['positive'] += 1
    roots = tuple(cube_root(v) for v in A)
    stats[str(sum(r is not None for r in roots))+'-axis'] += 1
    if any(r is None for r in roots):
        return
    a,b,c,d = (1/r for r in roots)
    p,q,r,s = shape
    G = ((Q(1),c,d),(a,p*a*c,q*a*d),(b,r*b*c,s*b*d))
    assert all(G[i][j]**3==G[i][0]**3+G[0][j]**3-1 for i in range(3) for j in range(3))
    if len(set(sum(G,())))==9 and min(sum(G,()))>0:
        witness(square(G))


def base_orbit(lines):
    P = (Q(36),Q(108))
    R = None
    profiles, intrinsic, records = set(),set(),[]
    for n in range(1,MAX_MULTIPLE+1):
        R = mordell_add(R,P)
        if R is None or R[0]==0:
            continue
        X,Y = R
        x,y = sorted(((324+Y)/(6*X),(324-Y)/(6*X)))
        assert x**3+y**3==9
        inside = 1<x<y<2
        if inside:
            profiles.add((x,y))
        for z in (x,y):
            if z>0 and 8<z**3<9:
                intrinsic.add(1-1/z**3)
        records.append(dict(n=n,strict=inside,den=max(x.denominator,y.denominator).bit_length()))
    small = {1-Q(i,d)**3 for d in range(2,MAX_AXIS_DEN+1) for i in range(1,d)
             if gcd(i,d)==1 and Q(1,9)<Q(i,d)**3<Q(1,8)}
    stats = Counter()
    for x,y in sorted(profiles):
        for shape in (quotient(x,y),quotient(y,x)):
            L,M,k = factors(shape)
            direct = lines[k] | {L/v for v in lines[M/L]}
            stats['catalogue'] += len(direct)
            for t in direct|small|intrinsic:
                lift(shape,t,stats)
    return dict(records=records,profiles=len(profiles),small=len(small),intrinsic=len(intrinsic),stats=stats)


def third(p,q,m,n):
    M,N = m**3-1,n**3-1
    x,y = p
    if p==q:
        u,v = N*y*y,-M*x*x
    else:
        u,v = q[0]-x,q[1]-y
    A = M*u**3+N*v**3
    if A==0:
        return None
    k = (-3*(M*x*u*u+N*y*v*v) if p==q else 3*(M*x*x*u+N*y*y*v))/A
    return x+k*u,y+k*v


def fixed_data():
    s = json.loads(Path('WitnessReverseHole.scan.jsonl').read_text())['sample']
    A,B = tuple(map(Q,s['first'])),tuple(map(Q,s['second']))
    w = tuple(map(Q,s['prior']))
    Y,X = map(Q,s['point'])
    # Pivot at 74. In the first grid interchange the two inner columns.
    yield (A[0],A[2],A[1]),(w[0],None,w[1]),(B[0],B[2],B[1])
    yield A,B,(X,None,Y)


def analogue(G):
    a,b,c = G
    r = a[0]*b[2]/(b[0]*a[2])
    d = a[0]*c[2]/(c[0]*a[2])
    m,n = r/d,1/r
    t = 1-(a[0]/b[0])**3
    assert m>1 and n>1 and t>0
    L0 = {(n,Q(1)),(Q(1),m)}
    L = L0
    for _ in range(2):
        L = L|{p for x,y in combinations_with_replacement(sorted(L),2) if (p:=third(x,y,m,n)) is not None}
    stats = Counter(fresh=len(L-L0))
    for x,y in sorted(L-L0):
        assert (m**3-1)*x**3+(n**3-1)*y**3==(m*n)**3-1
        if min(x,y)<=0:
            continue
        stats['positive_profiles']+=1
        lift(quotient(x,y,m,n),t,stats)
    return dict(m=str(m),n=str(n),t=str(t),source=[[str(q) if q is not None else None for q in row] for row in G],stats=stats)


def run():
    lines,total = catalogue()
    print(json.dumps(dict(catalogue=total,base=base_orbit(lines),analogues=list(map(analogue,fixed_data())))),flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    run()
