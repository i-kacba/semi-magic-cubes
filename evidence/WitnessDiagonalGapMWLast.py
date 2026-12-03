#!/usr/bin/env python3
"""The full two-generator CRT intersection on the R68 h=35/79 fiber."""

from fractions import Fraction as Q
import json
from math import gcd,lcm
from sys import set_int_max_str_digits

from WitnessDiagonalGapMWLattice import buckets, local, merge, secondary
from WitnessDiagonalGapMWProject import exact
from WitnessDiagonalGapMWRefine import closest, height, primes, symmetric
from WitnessFixedDiagonalGapRatio import SEEDS, start


def run(rows, budget):
    M,N,A = 1,1,[{(0,0)},{(0,0)}]
    steps = []
    remaining = list(rows)
    while any(A):
        options = []
        size = sum(map(len,A))
        for p,m,n,B in remaining:
            g,h = gcd(M,m),gcd(N,n)
            BB = [buckets(C,g,h) for C in B]
            count = [sum(len(V.get((i%g,j%h),())) for i,j in U) for U,V in zip(A,BB)]
            X,Y = lcm(M,m),lcm(N,n)
            d,e = X//M,Y//N
            k = sum(count)
            if k>budget or (steps and k>max(240,3*size)):
                continue
            if d*e==1 and k==size:
                continue
            options.append((k,d*e,p,m,n,BB,(p,m,n,B),count))
        if not options:
            break
        _,_,p,m,n,BB,row,count = min(options)
        A = [merge(U,V,M,N,m,n) for U,V in zip(A,BB)]
        assert list(map(len,A))==count
        X,Y = lcm(M,m),lcm(N,n)
        steps.append([p,m,n,X//M,Y//N,X,Y,count])
        M,N = X,Y
        remaining.remove(row)
    return M,N,A,steps


def main():
    set_int_max_str_digits(0)
    h,P = start(SEEDS[7][0])
    R = secondary(h,Q(154784799,625),Q(2189306398968,15625))
    assert h==Q(35,79)
    rows = [r for p in primes(3500) if (r:=local(h,P,R,p)) is not None]
    M,N,A,steps = run(rows,8000)
    print(json.dumps(dict(h=str(h),candidate_places=len(rows),periods=[M,N],
                          steps=steps,counts=list(map(len,A)),
                          closest=closest(M,N,A,8))),flush=True)
    words = sorted((symmetric(i,M),symmetric(j,N),t) for t,C in enumerate(A)
                   for i,j in C if abs(symmetric(i,M))+abs(symmetric(j,N))>14
                   and height((symmetric(i,M),symmetric(j,N)))<=24 and symmetric(j,N))
    if words and 48<min(M,N):
        print(json.dumps(dict(mode="outside_diamond",bound=24,words=words)),flush=True)
        for w in words:
            s,d = exact(h,P,R,w)
            print(json.dumps(dict(word=w,status=s,**(d or {}))),flush=True)


if __name__=="__main__":
    main()

