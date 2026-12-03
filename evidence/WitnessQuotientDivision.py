#!/usr/bin/env python3
"""Check two- and three-division in the marked quotient subgroup."""

import json
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from sys import set_int_max_str_digits

from cypari2 import Pari
from WitnessBandCosets import polynomial_roots, red
from WitnessDriftMordellSearch import local_add
from WitnessMovingEdgeTwists import add, multiple

K = 30875270770694991653714997
GENS = [(-290337261,2530035735696),(-261949677,3591782829792),
        (3105000003,173107648538532),(5806233363,442462001284512),
        (Q(40086847227,121),Q(10913990929048080,1331))]
GENS = [tuple(map(Q,g)) for g in GENS]


def evaluate(ops, points, vec):
    r = None
    for p,n in zip(points,vec,strict=True):
        for _ in range(n):
            r = ops(r,p)
    return r


def finite_images(n):
    for p in range(5,300,2):
        if K%p==0 or any(p%i==0 for i in range(2,isqrt(p)+1)):
            continue
        ys = {}
        for y in range(p):
            ys.setdefault(y*y%p,[]).append(y)
        pts = [None,*((x,y) for x in range(p) for y in ys.get((x**3+K)%p,()))]
        if len(pts)%n:
            continue
        op = lambda a,b,p=p: local_add(a,b,p)
        yield p,op,[red(g,p) for g in GENS],{evaluate(op,(q,),(n,)) for q in pts}


def preimages(T,n,pari):
    if T is None:
        return []
    x = pari("x")
    a,k = pari(str(T[0])),pari(K)
    if n==2:
        f = x**4-4*a*x**3-8*k*x-4*a*k
    else:
        f = (x-a)*(3*x*(x**3+4*k))**2-8*(x**3+k)*(x**6+20*k*x**3-8*k*k)
    results = []
    for r in polynomial_roots(f):
        ys = r**3+K
        if ys<0:
            continue
        u,v = isqrt(ys.numerator),isqrt(ys.denominator)
        if u*u==ys.numerator and v*v==ys.denominator:
            for y in {Q(-u,v),Q(u,v)}:
                if multiple((r,y),n)==T:
                    results.append((r,y))
    return results


def main():
    set_int_max_str_digits(0)
    pari = Pari()
    pari.allocatemem(16<<20,128<<20,silent=True)
    for n in (2,3):
        vecs = [v for v in product(range(n),repeat=len(GENS))
                if next((a for a in v if a),0)==1]
        tables = list(finite_images(n))
        kept = vecs
        cuts = []
        for p,op,G,image in tables:
            remaining = [v for v in kept if evaluate(op,G,v) in image]
            if len(remaining) < len(kept):
                cuts.append((p,len(remaining)))
            kept = remaining
        found = [(v,P) for v in kept for P in preimages(evaluate(add,GENS,v),n,pari)]
        print(json.dumps(dict(n=n,directions=len(vecs),places=[p for p,_,_,_ in tables],cuts=cuts,
                              survivor_labels=kept,
                              points=[dict(coeff=v,point=list(map(str,P))) for v,P in found])),flush=True)


if __name__=="__main__":
    main()
