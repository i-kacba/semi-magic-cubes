#!/usr/bin/env python3
"""Find explicit points in new cosets of the two marks on archived gap curves."""

import json
from fractions import Fraction as Q
from itertools import product
from math import isqrt, lcm
from pathlib import Path
from sys import argv, set_int_max_str_digits

from cypari2 import Pari

from WitnessDriftMordellSearch import local_add
from WitnessMovingEdgeTwists import add, multiple, point

SEEDS = (((32,135,183),(129,166,202)),((74,291,555),(333,394,592)),
         ((176,699,1227),(765,922,1318)))
EDGES = ((0,1),(1,2),(0,2))
EXTRA = {6095719:[(Q(13365,37),Q(13918,37))],
         170548651:[(Q(1221),Q(1258))],
         336080323:[(Q(35169,37),Q(39262,37))]}


def polynomial_roots(f):
    return [Q(str(-h.polcoef(0)/h.polcoef(1))) for h in f.factor()[0] if h.poldegree()==1]


def division(D, target, n, pari):
    if target is None:
        return []
    B = -432*D**2
    x = pari('x')
    a, d = (pari(str(v)) for v in (target[0],B))
    if n==2:
        f=x**4-4*a*x**3-8*d*x-4*a*d
    else:
        f=(x-a)*(3*x*(x**3+4*d))**2-8*(x**3+d)*(x**6+20*d*x**3-8*d*d)
    result = []
    for r in polynomial_roots(f):
        ys = r**3+B
        if ys < 0:
            continue
        p,q = isqrt(ys.numerator),isqrt(ys.denominator)
        if p*p != ys.numerator or q*q != ys.denominator:
            continue
        for sign in (-1,1):
            P = r,Q(sign*p,q)
            if multiple(P,n) == target:
                result.append(P)
    return result


def red(P,p):
    if P is None or any(x.denominator%p==0 for x in P):
        return None
    return tuple(x.numerator*pow(x.denominator,-1,p)%p for x in P)


def orbit(P,p):
    out=[None]
    R=P
    while R is not None:
        out.append(R)
        R=local_add(R,P,p)
    return out


def neg(P,p=None):
    if P is None:
        return None
    x,y=P
    return x,(-y if p is None else (-y)%p)


def certificate(D,P,Q2,R):
    for p in range(5,1000,2):
        if D%p==0 or any(p%i==0 for i in range(2,isqrt(p)+1)):
            continue
        P0,Q0,R0=(red(T,p) for T in (P,Q2,R))
        if None in (P0,Q0,R0):
            continue
        A,L=orbit(P0,p),orbit(Q0,p)
        B=set(L)
        if all(local_add(R0,neg(U,p),p) not in B for U in A):
            return dict(prime=p,orders=[len(A),len(L)],reductions=[P0,Q0,R0])
    return None


def read_bands(paths):
    for i,rs in enumerate(SEEDS):
        yield f'R52-{i}',rs
    for i,r in enumerate(x for s in Path(paths[0]).read_text().splitlines() if 'integral' in (x:=json.loads(s))):
        yield f'R79-{i}',r['integral']
    for i,r in enumerate(x for s in Path(paths[1]).read_text().splitlines() if 'band' in (x:=json.loads(s))):
        rs=tuple(tuple(map(Q,row)) for row in r['band'])
        L=lcm(*(x.denominator for row in rs for x in row))
        yield f'R76-{i}',tuple(tuple(int(x*L) for x in row) for row in rs)


def discover(name, rows, pari):
    for i,j in EDGES:
        D=rows[0][j]**3-rows[0][i]**3
        assert D==rows[1][j]**3-rows[1][i]**3>0
        P,Q2=(point(Q(D),Q(r[i]),Q(r[j])) for r in rows)
        hits=[]
        seen=set()

        def collect(R, relation):
            if R in seen:
                return
            seen.add(R)
            C=certificate(D,P,Q2,R)
            hits.append(dict(point=list(map(str,R)),relation=relation,certificate=C))

        for l in (2,3):
            for a,b in product(range(l),repeat=2):
                if a==b==0:
                    continue
                target=add(multiple(P,a),multiple(Q2,b))
                for R in division(D,target,l,pari):
                    collect(R,[l,a,b])
        if name.startswith('R52'):
            for a,b in EXTRA.get(D,[]):
                R=point(Q(D),a,b)
                if R not in (P,Q2):
                    collect(R,None)
        print(json.dumps(dict(band=name,edge=[i,j],hits=hits)),flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    pari=Pari()
    pari.allocatemem(16<<20,128<<20,silent=True)
    for name,rows in read_bands(argv[1:]):
        discover(name,rows,pari)
