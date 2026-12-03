#!/usr/bin/env python3
"""Project local restrictions onto the surviving R67 classes."""

from fractions import Fraction as Q
import json
from math import lcm
from sys import set_int_max_str_digits

from WitnessDiagonalGapMWLattice import FIBERS, secondary
from WitnessDiagonalGapMWSieve import inspect, ninth_poly, residue
from WitnessDiagonalGapMWRefine import (OLD, Place, closest, exact_multiple, height,
                                         old_state, prime_factors, primes, symmetric)
from WitnessFixedDiagonalGapRatio import SEEDS, add, cubic, start


P_LIMIT = 50000
IMAGE_LIMIT = 8
LOW_PLACES = OLD[0]+(2281,1951)


def image(loc,M,N):
    A,B = loc.multiple(loc.P,M),loc.multiple(loc.Q,N)
    S = {None}
    U = A
    while U is not None:
        S.add(U)
        if len(S)>IMAGE_LIMIT:
            return None
        U = loc.add(U,A)
    ans = set(S)
    U = B
    while U not in S:
        ans.update(loc.add(U,V) for V in S)
        if len(ans)>IMAGE_LIMIT:
            return None
        U = loc.add(U,B)
    return ans


def local_place(h,P,Q2,p):
    if any(v.denominator%p==0 for v in (h,*P,*Q2)):
        return None
    r = residue(h,p)
    if (1-r*r)%p==0 or (1+r*r+r**4)%p==0:
        return None
    return Place(h,P,Q2,p)


def value(loc,R):
    p = loc.p
    F = ninth_poly(loc.h,1,0,0) if R is None else ninth_poly(loc.h,*R)
    return F%p


def is_cube(loc,R):
    p = loc.p
    r = value(loc,R)
    return not r or pow(r,(p-1)//3,p)==1


def word(loc,i,j,t):
    def signed(P,n):
        return loc.multiple(P,n) if n>=0 else loc.multiple((P[0],-P[1]%loc.p),-n)
    R = loc.add(signed(loc.P,i),signed(loc.Q,j))
    return loc.add(R,loc.T) if t else R


def projected(h,P,Q2,M,N,A,used):
    steps = []
    pool = []
    for p in primes(P_LIMIT):
        if p in used or (loc:=local_place(h,P,Q2,p)) is None:
            continue
        S = image(loc,M,N)
        if S is not None:
            pool.append((loc,S))
    all_places = [loc for loc,_ in pool]
    while any(A):
        options = []
        for loc,S in pool:
            cache = {}
            def good(i,j,t):
                R = word(loc,i,j,t)
                if R not in cache:
                    C = [loc.add(R,V) for V in S]
                    ok = any(is_cube(loc,U) for U in C)
                    cache.update((U,ok) for U in C)
                return cache[R]
            B = [{(i,j) for i,j in U if good(symmetric(i,M),symmetric(j,N),t)}
                 for t,U in enumerate(A)]
            if sum(map(len,B))<sum(map(len,A)):
                options.append((sum(map(len,B)),len(S),loc.p,loc,S,B))
        if not options:
            break
        _,k,p,loc,S,B = min(options)
        m = loc.order(loc.P,M*k,prime_factors(M*k))
        n = loc.order(loc.Q,N*k,prime_factors(N*k))
        assert m and n and lcm(M,m)//M<=k and lcm(N,n)//N<=k
        steps.append([p,m,n,k,lcm(M,m)//M,lcm(N,n)//N,list(map(len,B))])
        A = B
        pool.remove((loc,S))
    for loc in all_places:
        S = image(loc,M,N)
        k = len(S)
        loc.m = loc.order(loc.P,M*k,prime_factors(M*k))
        loc.n = loc.order(loc.Q,N*k,prime_factors(N*k))
        loc.cube = {i**3%loc.p for i in range(loc.p)}
    return A,steps,all_places


def full(M,N,A,pool):
    remaining = list(pool)
    steps = []
    while any(A):
        size = sum(map(len,A))
        options = []
        for loc in remaining:
            X,Y = lcm(M,loc.m),lcm(N,loc.n)
            d,e = X//M,Y//N
            if d*e*size>120000:
                continue
            X,Y,B = loc.refine(M,N,A)
            k = sum(map(len,B))
            if k>3500 or (d*e==1 and k==size):
                continue
            options.append((k,d*e,loc.p,loc,X,Y,B))
        if not options:
            break
        _,_,_,loc,X,Y,B = min(options)
        steps.append([loc.p,loc.m,loc.n,X//M,Y//N,X,Y,list(map(len,B))])
        remaining.remove(loc)
        M,N,A = X,Y,B
    return M,N,A,steps


def exact(h,P,Q2,w):
    i,j,t = w
    R = add(h,exact_multiple(h,P,i),exact_multiple(h,Q2,j))
    if t:
        R = add(h,R,(h*h/(1-h*h),Q(0)))
    status,data = inspect(h,R)
    return status,data


def projection_witnesses(M,N,w,steps,pool):
    i,j,t = w
    witnesses = []
    for p,_,_,_,d,e,_ in steps:
        loc = next(loc for loc in pool if loc.p==p)
        cube_lifts = ((a,b,value(loc,word(loc,i%M+M*a,j%N+N*b,t)))
                      for a in range(d) for b in range(e))
        a,b,v = next((a,b,v) for a,b,v in cube_lifts if v in loc.cube)
        z = next(z for z in range(p) if z**3%p==v)
        witnesses.append([p,a,b,z])
    return witnesses


def new_fiber():
    h,P = start(SEEDS[7][0])
    Q2 = secondary(h,Q(154784799,625),Q(2189306398968,15625))
    assert h==Q(35,79) and Q2[1]**2==cubic(h,Q2[0])
    bound = 14
    words = [(n,j,t) for n in range(-bound,bound+1)
             for j in range(-bound+abs(n),bound-abs(n)+1) if j for t in (0,1)]
    pool = [loc for p in primes(500) if (loc:=local_place(h,P,Q2,p)) is not None]
    tests = {loc.p:{w for w in words if is_cube(loc,word(loc,*w))} for loc in pool}
    live = set(words)
    steps = []
    prefix = {w:0 for w in words}
    unused = set(tests)
    while live and unused:
        p = min(unused,key=lambda p:(len(live&tests[p]),p))
        chosen = live&tests[p]
        if chosen==live:
            break
        live = chosen
        unused.remove(p)
        for w in live:
            prefix[w] += 1
        steps.append([p,len(live)])
    print(json.dumps(dict(mode="new_fiber",h=str(h),mark=list(map(str,P)),second=list(map(str,Q2)),
                          bound=bound,total=len(words),steps=steps,live=sorted(live))),flush=True)
    best = None
    order = sorted(words,key=lambda w:(-prefix[w],height(w),abs(w[0])+abs(w[1]),w))
    for w in order[:12]:
        s,d = exact(h,P,Q2,w)
        if d and best is None:
            reject = steps[prefix[w]][0] if prefix[w]<len(steps) else None
            best = dict(word=w,passed=prefix[w],failure=reject,**d)
        print(json.dumps(dict(mode="new_trial",word=w,status=s,prefix=prefix[w])),flush=True)
    if best:
        print(json.dumps(dict(mode="new_control",**best)),flush=True)


def main():
    set_int_max_str_digits(0)
    seed,a,b = FIBERS[0]
    h,P = start(SEEDS[seed][0])
    Q2 = secondary(h,a,b)
    M,N,A = old_state(h,P,Q2,LOW_PLACES)
    assert (M,N,list(map(len,A)))==(384,144,[118,97])
    out,steps,pool = projected(h,P,Q2,M,N,A,LOW_PLACES)
    print(json.dumps(dict(mode="projection",h=str(h),tried=len(pool),steps=steps,
                          periods=[M,N],counts=list(map(len,out)),classes=closest(M,N,out,100))),
          flush=True)
    X,Y,live,tail = full(M,N,A,[loc for loc in pool if loc.p<3500])
    print(json.dumps(dict(mode="full",prime_limit=3500,periods=[X,Y],steps=tail,
                          counts=list(map(len,live)))),flush=True)
    words = sorted((symmetric(i,M),symmetric(j,N),t) for t,C in enumerate(out)
                   for i,j in C if 36<height((symmetric(i,M),symmetric(j,N)))<=48
                   and abs(symmetric(j,N))>=3)
    print(json.dumps(dict(mode="candidate_box",height=[37,48],min_abs_j=3,words=words)),flush=True)
    for w in words:
        s,d = exact(h,P,Q2,w)
        reject = [loc.p for loc in pool if not loc.accepts(*w)]
        witnesses = projection_witnesses(M,N,w,steps,pool)
        print(json.dumps(dict(word=w,status=s,actual_rejections=reject,
                              projection_witnesses=witnesses,**(d or {}))),flush=True)
    new_fiber()


if __name__=="__main__":
    main()

