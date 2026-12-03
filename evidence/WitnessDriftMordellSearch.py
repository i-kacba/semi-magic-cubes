#!/usr/bin/env python3
"""Sieve a signed diamond on the outer cube gap of the four R79 bands."""

import json
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import add, multiple, point
from WitnessRationalSupport import witness


BOUND = 32


def primes(limit):
    return [p for p in range(7,limit,6) if all(p%d for d in range(2,isqrt(p)+1))]


def local_add(P, R, p):
    if P is None or R is None:
        return P if R is None else R
    x,y = P
    u,v = R
    if x == u:
        if y != v or not y:
            return None
        m = 3*x*x*pow(2*y,-1,p) % p
    else:
        m = (v-y)*pow(u-x,-1,p) % p
    z = (m*m-x-u) % p
    return z,(m*(x-z)-y) % p


def local_point(H, row, p):
    a,_,b = map(int,row)
    if (b-a)%p == 0:
        return None
    x = 12*H*pow(b-a,-1,p) % p
    return x,-3*(a+b)*x % p


def steps(P, B, p):
    out = [None]
    for _ in range(B):
        out.append(local_add(out[-1],P,p))
    return {i: (None if out[abs(i)] is None else (out[abs(i)][0],
             (out[abs(i)][1] if i>=0 else -out[abs(i)][1]) % p))
             for i in range(-B,B+1)}


def diamond(B):
    return [(n,j) for n in range(-B,B+1) for j in range(-B,B+1) if abs(n)+abs(j)<=B]


def test(rows,H,M,P,R,w,stats):
    S = add(multiple(P,w[0]),multiple(R,w[1]))
    if S is None or not S[0]:
        stats['pole'] += 1
        return None
    X,Y = S
    a,b = (-Y-36*H)/(6*X),(36*H-Y)/(6*X)
    assert b**3-a**3==H
    c = a**3+M
    if min(a,b,c)<=0:
        stats['nonpositive'] += 1
        return None
    if len({*(x**3 for r in rows for x in r),a**3,b**3,c})!=9:
        stats['repeated'] += 1
        return None
    stats['positive_distinct'] += 1
    values = square((*tuple(tuple(x**3 for x in row) for row in rows),(a**3,c,b**3)))
    assert len({sum(r) for r in (*values,*zip(*values))})==1
    z = cube_root(c)
    if z is not None:
        witness(square((*rows,(a,z,b))))
    obstruction = None
    for p in primes(500):
        if c.denominator % p:
            residue = c.numerator*pow(c.denominator,-1,p) % p
            if residue not in {x**3%p for x in range(p)}:
                obstruction = [p,c.numerator%p,c.denominator%p,residue]
                break
    return dict(word=w, outer=list(map(str,(a,b))), midpoint=str(c), obstruction=obstruction)


def scan(rows,B):
    H,M = (rows[0][i]**3-rows[0][0]**3 for i in (2,1))
    assert 0 < M < H and H == rows[1][2]**3-rows[1][0]**3 and M == rows[1][1]**3-rows[1][0]**3
    P,R = [point(H,r[0],r[2]) for r in rows]
    todo = diamond(B)
    places = []
    for p in primes(500):
        if not H%p:
            continue
        L,U = [local_point(int(H),r,p) for r in rows]
        if L is None or U is None:
            continue
        S,T = steps(L,B,p),steps(U,B,p)
        cubes = {x**3%p for x in range(p)}
        before = len(todo)
        kept = []
        for n,j in todo:
            V = local_add(S[n],T[j],p)
            if V is None or ((-V[1]-36*int(H))**3+216*int(M)*V[0]**3)%p in cubes:
                kept.append((n,j))
        if len(kept)<before:
            todo = kept
            places.append([p,before,len(todo)])
    stats=Counter()
    for w in todo:
        test(rows,H,M,P,R,w,stats)
    # Exact small probes check denominators independently of the sieve.
    probes = []
    for w in ((1,1),(1,-1),(2,0),(0,2),(2,1),(1,2),(2,-1),(1,-2)):
        if (result:=test(rows,H,M,P,R,w,Counter())) is not None:
            probes.append(result)
    return dict(bound=B,labels=len(diamond(B)),places=places,surviving=todo,stats=stats,probes=probes)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    records = [r for s in Path(argv[1]).read_text().splitlines() if 'integral' in (r:=json.loads(s))]
    assert len(records)==4
    for i,r in enumerate(records):
        rows = tuple(tuple(map(Q,row)) for row in r['integral'])
        print(json.dumps(dict(band=i,**scan(rows,int(argv[2]) if len(argv)>2 else BOUND)),sort_keys=True),flush=True)
