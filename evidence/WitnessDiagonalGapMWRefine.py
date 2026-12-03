#!/usr/bin/env python3
"""Refine the R66 CRT classes before attempting high rational lifts."""

from fractions import Fraction as Q
import json
from math import gcd, isqrt, lcm
from sys import set_int_max_str_digits

from WitnessDiagonalGapMWLattice import FIBERS, buckets, local, merge, secondary
from WitnessDiagonalGapMWSieve import inspect, ninth_poly, residue
from WitnessFixedDiagonalGapRatio import SEEDS, add, start


OLD = (
    (19,31,211,1153,1051),
    (13,307,67,157,151,163,379,181,283,571,457,127,103,109,853,619,277,211),
)
LIMIT = 12000
GROWTH = 12


def primes(limit):
    flag = bytearray(b"\1") * limit
    flag[:2] = b"\0\0"
    for p in range(2,isqrt(limit)+1):
        if flag[p]:
            flag[p*p::p] = b"\0"*len(flag[p*p::p])
    return [p for p in range(7,limit,6) if flag[p]]


def prime_factors(n):
    ans = []
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            ans.append(p)
            while n%p==0:
                n //= p
    if n>1:
        ans.append(n)
    return ans


def symmetric(r, M):
    return r-M if 2*r>=M else r


def closest(M,N,A,number):
    ans = []
    for t,S in enumerate(A):
        words = [(symmetric(i,M),symmetric(j,N),t) for i,j in S]
        ans.append(sorted(words,key=lambda w: (height(w),abs(w[0])+abs(w[1]),w))[:number])
    return ans


def height(w):
    return max(abs(w[0]),abs(w[1]))


def crt_step(M,N,A,row):
    p,m,n,B = row
    g,h = gcd(M,m),gcd(N,n)
    out = [merge(U,buckets(V,g,h),M,N,m,n) for U,V in zip(A,B)]
    return lcm(M,m),lcm(N,n),out


def old_state(h,P,Q2,ps):
    M,N,A = 1,1,[{(0,0)},{(0,0)}]
    for p in ps:
        M,N,A = crt_step(M,N,A,local(h,P,Q2,p))
    return M,N,A


class Place:
    def __init__(self,h,P,Q2,p):
        self.p = p
        r = residue(h,p)
        self.h = r
        self.a = 9*(1-r*r)%p
        self.ai = pow(self.a,-1,p)
        self.b = 9*(1-2*r*r)%p
        self.c = 3*(1-4*r*r)%p
        self.P,self.Q = [tuple(residue(v,p) for v in R) for R in (P,Q2)]
        self.T = r*r*pow((1-r*r)%p,-1,p)%p,0
        self.cube = None
        self.m = self.n = 0
        self.cache = {}

    def add(self,R,S):
        if R is None:
            return S
        if S is None:
            return R
        p = self.p
        x,y = R
        u,v = S
        if x==u and (y+v)%p==0:
            return None
        s = ((3*self.a*x*x+2*self.b*x+self.c)*pow(2*y%p,-1,p) if x==u
             else (v-y)*pow((u-x)%p,-1,p)) % p
        w = ((s*s-self.b)*self.ai-x-u) % p
        return w,(s*(x-w)-y)%p

    def multiple(self,P,n):
        R = None
        while n:
            if n&1:
                R = self.add(R,P)
            P = self.add(P,P)
            n //= 2
        return R

    def order(self,P,bound,fs):
        if self.multiple(P,bound) is not None:
            return 0
        for p in fs:
            while bound%p==0 and self.multiple(P,bound//p) is None:
                bound //= p
        return bound

    def accepts(self,i,j,t):
        i,j = i%self.m,j%self.n
        key = i,j,t
        if key not in self.cache:
            R = self.add(self.multiple(self.P,i),self.multiple(self.Q,j))
            if t:
                R = self.add(R,self.T)
            F = ninth_poly(self.h,1,0,0) if R is None else ninth_poly(self.h,*R)
            self.cache[key] = F % self.p in self.cube
        return self.cache[key]

    def refine(self,M,N,A):
        X,Y = lcm(M,self.m),lcm(N,self.n)
        return X,Y,[{(i,j) for a,b in S for i in range(a,X,M) for j in range(b,Y,N)
                     if self.accepts(i,j,t)} for t,S in enumerate(A)]


def places(h,P,Q2,M,N,ps):
    c = lcm(*range(1,GROWTH+1))
    L1,L2 = c*M,c*N
    fs = prime_factors(lcm(L1,L2))
    den = h.denominator*P[0].denominator*P[1].denominator*Q2[0].denominator*Q2[1].denominator
    for p in primes(LIMIT):
        if p in ps or den%p==0:
            continue
        r = residue(h,p)
        if (1-r*r)%p==0 or (1+r*r+r**4)%p==0:
            continue
        loc = Place(h,P,Q2,p)
        m = loc.order(loc.P,L1,fs)
        n = loc.order(loc.Q,L2,fs)
        if not m or not n or (m//gcd(m,M))*(n//gcd(n,N))>GROWTH:
            continue
        loc.m,loc.n = m,n
        loc.cube = {i**3%p for i in range(p)}
        yield loc


def refine(M,N,A,pool):
    steps,used = [],[]
    while any(A):
        size = sum(map(len,A))
        choices = []
        for loc in pool:
            lift = (loc.m//gcd(M,loc.m))*(loc.n//gcd(N,loc.n))
            if lift>GROWTH:
                continue
            X,Y,B = loc.refine(M,N,A)
            c = sum(map(len,B))
            if c>=size:
                continue
            choices.append((lift!=1,c,lift,loc.p,loc,X,Y,B))
        if not choices:
            break
        _,_,_,_,loc,X,Y,B = min(choices)
        used.append(loc)
        pool.remove(loc)
        M,N,A = X,Y,B
        steps.append([loc.p,loc.m,loc.n,M,N,list(map(len,A))])
    return M,N,A,steps,used


def run(k):
    seed,x,y = FIBERS[k]
    rect,name = SEEDS[seed]
    h,P = start(rect)
    Q2 = secondary(h,x,y)
    M,N,A = old_state(h,P,Q2,OLD[k])
    pool = list(places(h,P,Q2,M,N,OLD[k]))
    profile = [[loc.p,loc.m,loc.n] for loc in pool]
    if k==1:
        U,V,C,small,_ = refine(M,N,A,[p for p in pool if p.p<2000])
        print(json.dumps(dict(seed=name,mode="smaller_places",steps=small,
                              current=[U,V,list(map(len,C))])),flush=True)
    X,Y,B,steps,used = refine(M,N,A,pool)
    counts = [len(S) for S in B]
    print(json.dumps(dict(seed=name,h=str(h),old=[M,N,list(map(len,A))],closest_old=closest(M,N,A,5),
                          overlap_places=profile,steps=steps,current=[X,Y,counts],
                          closest=closest(X,Y,B,8))),flush=True)
    return h,P,Q2,M,N,A,X,Y,B,used,pool


def exact_multiple(h,P,n):
    if n<0:
        P,n = (P[0],-P[1]),-n
    R = None
    while n:
        if n&1:
            R = add(h,R,P)
        n //= 2
        if n:
            P = add(h,P,P)
    return R


def small_words(h,P,Q2,M,N,A,used,pool):
    # 36 is below half of either period on this fiber.
    bound = 36
    assert 2*bound<min(M,N)
    words = sorted((symmetric(i,M),symmetric(j,N),t) for t,C in enumerate(A) for i,j in C
                   if 8<height((symmetric(i,M),symmetric(j,N)))<=bound and
                   abs(symmetric(j,N))>=3)
    active,checks = words,[]
    for _ in pool[:]:
        if not active:
            break
        loc = min(pool,key=lambda p: (sum(p.accepts(*w) for w in active),p.p))
        keep = [w for w in active if loc.accepts(*w)]
        if keep==active:
            break
        checks.append([loc.p,loc.m,loc.n,len(active),len(keep)])
        active = keep
        pool.remove(loc)
    T = h*h/(1-h*h),Q(0)
    print(json.dumps(dict(mode="outside_old_box",bound=bound,words=words,checks=checks,
                          surviving_checks=active)),flush=True)
    for i,j,t in words:
        R = add(h,exact_multiple(h,P,i),exact_multiple(h,Q2,j))
        if t:
            R = add(h,R,T)
        status,data = inspect(h,R)
        print(json.dumps(dict(word=[i,j,t],status=status,**(data or {}))),flush=True)


if __name__=="__main__":
    set_int_max_str_digits(0)
    run(1)
    h,P,Q2,_,_,_,M,N,A,used,pool = run(0)
    small_words(h,P,Q2,M,N,A,used,pool)

