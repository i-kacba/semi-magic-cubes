#!/usr/bin/env python3
"""Intersect complete two-generator reduction tables and test small lifts."""

import json
from fractions import Fraction as Q
from math import gcd, isqrt, lcm
from sys import set_int_max_str_digits

from WitnessDiagonalGapMWSieve import inspect, multiple, ninth_poly, residue
from WitnessFixedDiagonalGapRatio import SEEDS, add, cubic, start


FIBERS = ((4,301,21070),(5,393183,295753248))
PRIMES = [p for p in range(7,1500,6) if all(p%d for d in range(2,isqrt(p)+1))]
MAX_LOCAL = 6000
MAX_CLASSES = 12000
HEIGHT = 8


def secondary(h, x, y):
    H,D = h.numerator,h.denominator
    a = 9*(D*D-H*H)
    return Q(x+9*H*H,a),Q(y,a*D)


def local(h, P, Q2, p):
    if any(v.denominator%p==0 for v in (h,*P,*Q2)):
        return None
    h = residue(h,p)
    a = 9*(1-h*h)%p
    if not a or (1+h*h+h**4)%p==0:
        return None
    ai,b,c = pow(a,-1,p),9*(1-2*h*h)%p,3*(1-4*h*h)%p
    T = h*h*pow((1-h*h)%p,-1,p)%p,0
    P,Q2 = [tuple(residue(v,p) for v in X) for X in (P,Q2)]

    def plus(R,S):
        if R is None:
            return S
        if S is None:
            return R
        x,y = R
        u,v = S
        if x==u and (y+v)%p==0:
            return None
        if x==u:
            slope = (3*a*x*x+2*b*x+c)*pow(2*y%p,-1,p)%p
        else:
            slope = (v-y)*pow((u-x)%p,-1,p)%p
        w = ((slope*slope-b)*ai-x-u)%p
        return w,(slope*(x-w)-y)%p

    def orbit(mark):
        ans = [None]
        R = mark
        while R is not None:
            ans.append(R)
            R = plus(R,mark)
            assert len(ans)<=p+1+2*isqrt(p)+2
        return ans

    A,B = orbit(P),orbit(Q2)
    if len(A)*len(B)>MAX_LOCAL:
        return None
    cubes = {x**3%p for x in range(p)}
    cache = {None:ninth_poly(h,1,0,0)%p in cubes}

    def allowed(R):
        if R not in cache:
            cache[R] = ninth_poly(h,*R)%p in cubes
        return cache[R]

    classes = [set(),set()]
    for i,R in enumerate(A):
        for j,S in enumerate(B):
            U = plus(R,S)
            for t,V in enumerate((U,plus(U,T))):
                if allowed(V):
                    classes[t].add((i,j))
    return p,len(A),len(B),classes


def buckets(points, g, h):
    answer = {}
    for i,j in points:
        answer.setdefault((i%g,j%h),[]).append((i,j))
    return answer


def merge(A, B, M, N, m, n):
    g,h = gcd(M,m),gcd(N,n)
    k,l = m//g,n//h
    a,b = pow(M//g,-1,k),pow(N//h,-1,l)
    return {
        (i+M*((u-i)//g*a%k),j+N*((v-j)//h*b%l))
        for i,j in A for u,v in B.get((i%g,j%h),())
    }


def plan(rows, early_budget):
    M,N,A = 1,1,[{(0,0)},{(0,0)}]
    rows = list(rows)
    steps = []
    used = []
    while any(A):
        options = []
        for p,m,n,B in rows:
            g,h = gcd(M,m),gcd(N,n)
            BB = [buckets(C,g,h) for C in B]
            count = [sum(len(V.get((i%g,j%h),())) for i,j in U) for U,V in zip(A,BB)]
            newM,newN = lcm(M,m),lcm(N,n)
            lift = (newM//M)*(newN//N)
            size = sum(count)
            if size>MAX_CLASSES or (used and size>early_budget and size>2*sum(map(len,A))):
                continue
            if lift==1 and count==list(map(len,A)):
                continue
            options.append((size,lift,newM*newN,p,count,BB))
        if not options:
            break
        _,_,_,p,count,BB = min(options)
        row = next(r for r in rows if r[0]==p)
        _,m,n,B = row
        A = [merge(U,V,M,N,m,n) for U,V in zip(A,BB)]
        assert list(map(len,A))==count
        M,N = lcm(M,m),lcm(N,n)
        steps.append([p,m,n,list(map(len,B)),M,N,count])
        used.append(row)
        rows.remove(row)
    return M,N,A,steps,used


def first_failure(i,j,t,rows):
    return next((k for k,(_,m,n,C) in enumerate(rows) if (i%m,j%n) not in C[t]),len(rows))


def exact(h, P, Q2, M, N, A, selected, pool, new_j):
    T = h*h/(1-h*h),Q(0)
    pts = {i:multiple(h,P,i) for i in range(-HEIGHT,HEIGHT+1)}
    states = {}
    best = None
    survivors = []
    positives = []
    for j in range(-HEIGHT,HEIGHT+1):
        if abs(j)<new_j:
            continue
        Qj = multiple(h,Q2,j)
        for i,Pi in pts.items():
            R = add(h,Pi,Qj)
            for t,S in enumerate((R,add(h,R,T))):
                state,value = inspect(h,S)
                states[state] = states.get(state,0)+1
                passes = first_failure(i,j,t,selected)
                valid = passes==len(selected)
                assert valid==((i%M,j%N) in A[t])
                if valid:
                    survivors.append([i,j,t,state])
                    if value:
                        positives.append(dict(n=i,j=j,translated=t,**value))
                if value:
                    score = (passes,-max(abs(i),abs(j)),-abs(i)-abs(j),j,i,t)
                    if best is None or score>best[0]:
                        best = score,value
    if best:
        (passes,_,_,j,i,t),value = best
        p = selected[passes][0] if passes<len(selected) else None
        best = dict(n=i,j=j,translated=t,passed=passes,first_obstruction=p,**value)
    extra = [r for r in pool if r not in selected]
    active = survivors
    checks = []
    while active and extra:
        def restrict(row):
            _,m,n,B = row
            return [w for w in active if (w[0]%m,w[1]%n) in B[w[2]]]
        choice = min(extra,key=lambda r: (len(restrict(r)),r[0]))
        kept = restrict(choice)
        if len(kept)==len(active):
            break
        p,m,n,B = choice
        for w in positives:
            i,j,t = w["n"],w["j"],w["translated"]
            if "box_obstruction" not in w and (i%m,j%n) not in B[t]:
                w["box_obstruction"] = p
        checks.append([p,m,n,len(active),len(kept)])
        active = kept
        extra.remove(choice)
    return states,survivors,checks,active,positives,best


def main():
    set_int_max_str_digits(0)
    for k,x,y in FIBERS:
        rect,name = SEEDS[k]
        h,P = start(rect)
        Q2 = secondary(h,x,y)
        assert Q2[1]**2==cubic(h,Q2[0])
        rows = [r for p in PRIMES if (r:=local(h,P,Q2,p)) is not None]
        M,N,A,steps,used = plan(rows,1800 if k==4 else 256)
        print(json.dumps(dict(seed=name,h=str(h),mark=list(map(str,P)),second=list(map(str,Q2)),
                              scanned_good_places=len(rows),steps=steps,periods=[M,N],
                              classes=[sorted(S) for S in A] if sum(map(len,A))<=100 else
                              list(map(len,A)))),flush=True)
        counts,survivors,checks,active,positive,best = exact(h,P,Q2,M,N,A,used,rows,3 if k==4 else 1)
        print(json.dumps(dict(seed=name,height=HEIGHT,min_abs_j=3 if k==4 else 1,
                              counts=counts,small_survivors=survivors,box_checks=checks,
                              final_box=active,positive_survivors=positive,control=best)),flush=True)


if __name__=="__main__":
    main()

