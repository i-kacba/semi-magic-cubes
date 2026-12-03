#!/usr/bin/env python3
"""Mordell–Weil congruences for the fixed diagonal-gap fibers."""

import json
from math import gcd, isqrt, lcm
from sys import set_int_max_str_digits

from WitnessFixedDiagonalGapRatio import SEEDS, add, decode, inspect, start


PRIMES = tuple(p for p in range(7,600) if p%3==1
               and all(p%d for d in range(2,isqrt(p)+1)))
CAP = 24000


def modq(x,p):
    return x.numerator*pow(x.denominator,-1,p)%p


def finite_add(p,a,b,x,y):
    if x is None:
        return y
    if y is None:
        return x
    u,v=x
    w,z=y
    if u==w and (v+z)%p==0:
        return None
    s = ((3*a*u*u+2*b*u+c1)%p)*pow(2*v,-1,p)%p if u==w else (z-v)*pow(w-u,-1,p)%p
    n = ((s*s-b)*pow(a,-1,p)-u-w)%p
    return n,(s*(u-n)-v)%p


def site(h,P,p):
    try:
        h0 = modq(h,p)
        p0 = tuple(modq(x,p) for x in P)
        H = h0*h0%p
        A = (1-H)%p
        a = 9*A%p
        b = 9*(1-2*H)%p
        c = 3*(1-4*H)%p
        T = H*pow(A,-1,p)%p,0
    except ValueError:
        return None
    if (3*T[0]**2+3*T[0]+1)%p==0:
        return None
    def plus(x,y):
        if x is None:
            return y
        if y is None:
            return x
        u,v=x
        w,z=y
        if u==w and (v+z)%p==0:
            return None
        s = (3*a*u*u+2*b*u+c)*pow(2*v,-1,p)%p if u==w else (z-v)*pow(w-u,-1,p)%p
        n = ((s*s-b)*pow(a,-1,p)-u-w)%p
        return n,(s*(u-n)-v)%p
    cubes = {z**3%p for z in range(p)}
    def value(x,sign):
        if x is None:
            return 54*(1+3*H)%p
        U,V = x
        B = U+1
        K = B**3-U**3
        return (54*B**3*U**6+18*H*B*(2*B**3+U**3)**2*U**2-(sign*V*U-K)**3)%p
    points = [None]
    current = p0
    while current is not None:
        points.append(current)
        current = plus(current,p0)
        assert len(points)<p+2+2*isqrt(p)
    masks = []
    for sign in (1,-1):
        for translate in (False,True):
            masks.append({i for i,pt in enumerate(points)
                          if value(plus(pt,T) if translate else pt,sign) in cubes})
    return p,len(points),masks


def merge(M,R,d,A):
    g = gcd(M,d)
    L = lcm(M,d)
    inv = pow(M//g,-1,d//g)
    pieces = {}
    for a in A:
        pieces.setdefault(a%g,[]).append(a)
    return L,{r+M*((((a-r)//g)*inv)%(d//g))
              for r in R for a in pieces.get(r%g,())}


def sieve(sites,branch):
    M,R = 1,{0}
    selections = []
    remaining = list(sites)
    while R:
        opts = []
        for p,d,A in remaining:
            if lcm(M,d)>CAP:
                continue
            L,S = merge(M,R,d,A[branch])
            # Compare densities without using the approximate values as evidence.
            if len(S)*M < len(R)*L:
                opts.append((len(S)/L,L,p,d,S))
        if not opts:
            break
        _,M,p,d,R = min(opts,key=lambda x:x[:4])
        selections.append([p,d,M,len(R)])
        remaining = [s for s in remaining if s[0]!=p]
    return M,R,selections


def run():
    for rect,name in SEEDS:
        h,P = start(rect)
        sites = [s for p in PRIMES if (s:=site(h,P,p)) is not None]
        for branch in range(4):
            M,R,via = sieve(sites,branch)
            ptests = [p for p,_,_,_ in via]
            pts = [1<=n<=22 and n%M in R for n in range(1,23)]
            print(json.dumps(dict(seed=name,branch=branch,sites=len(sites),via=via,
                                  modulus=M,count=len(R),first=sorted(R)[:12],
                                  small=[i for i,b in enumerate(pts,1) if b])),flush=True)


if __name__=="__main__":
    set_int_max_str_digits(0)
    run()
