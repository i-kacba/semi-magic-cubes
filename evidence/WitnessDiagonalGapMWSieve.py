#!/usr/bin/env python3
"""Sieve the signed R64 subgroup by the reduced ninth polynomial."""

import json
from fractions import Fraction as Q
from math import gcd, lcm, isqrt

from WitnessFixedDiagonalGapRatio import SEEDS, add, start
from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessRationalSupport import witness


def quad(u, w=1):
    return 3*u*u + 3*u*w*w + w**4


def ninth_poly(h, u, v, w=1):
    m = u+w*w
    return (54*m**3*u**6 + 18*m*u*u*(2*m**3+u**3)**2*h*h
            - (u*v*w-quad(u,w)*w*w)**3)


def residue(q, p):
    return q.numerator * pow(q.denominator, -1, p) % p


def local(h, P, p, extra=None, offset=0):
    coords = (*P,*extra) if extra else P
    if h.denominator % p == 0 or any(q.denominator % p == 0 for q in coords):
        return None
    h = residue(h,p)
    a = 9*(1-h*h) % p
    if not a or (1+h*h+h**4) % p == 0:
        return None
    b,c = 9*(1-2*h*h),3*(1-4*h*h)
    P = tuple(residue(q,p) for q in P)
    T = (h*h*pow((1-h*h)%p,-1,p)%p,0)

    def advance(R, S):
        if R is None:
            return S
        if S is None:
            return R
        x,y = R
        u,v = S
        if x == u:
            if (y+v)%p == 0:
                return None
            m = (3*a*x*x+2*b*x+c)*pow(2*y%p,-1,p)
        else:
            m = (v-y)*pow((u-x)%p,-1,p)
        w = (m*m-b)*pow(a,-1,p)-x-u
        return w%p,(m*(x-w)-y)%p

    cubes = {x**3%p for x in range(p)}

    def allowed(R):
        return ninth_poly(h,1,0,0)%p in cubes if R is None else ninth_poly(h,*R)%p in cubes

    base = None
    if extra:
        u,v = (residue(q,p) for q in extra)
        if offset<0:
            v = -v%p
        for _ in range(abs(offset)):
            base = advance(base,(u,v))
    classes = [[],[]]
    R,n = None,0
    while True:
        B = advance(R,base)
        for j,S in enumerate((B,advance(B,T))):
            if allowed(S):
                classes[j].append(n)
        R,n = advance(R,P),n+1
        if R is None:
            break
        assert n <= p+1+2*isqrt(p)+2
    return p,n,classes


def join(M, A, period, B):
    """Generalized CRT, grouped by the overlap modulus."""
    g = gcd(M,period)
    k = period//g
    inv = pow(M//g,-1,k)
    buckets = {}
    for b in B:
        buckets.setdefault(b%g,[]).append(b)
    return sorted(a+M*((b-a)//g*inv%k) for a in A for b in buckets.get(a%g,()))


def sieve(rows, limit=5000, cap=15000):
    M, A = 1, [[0],[0]]
    steps = []
    remaining = list(rows)
    while any(A):
        options = []
        for p,m,B in remaining:
            g = gcd(M,m)
            sizes = []
            for old,new in zip(A,B):
                counts = {}
                for b in new:
                    counts[b%g] = counts.get(b%g,0)+1
                sizes.append(sum(counts.get(a%g,0) for a in old))
            if sum(sizes) > cap or (m//g > 1 and sum(sizes) >= sum(map(len,A))*3):
                continue
            new_M = lcm(M,m)
            if new_M == M and sizes == list(map(len,A)):
                continue
            options.append((sum(sizes),new_M,p,m,B))
        if not options:
            break
        _,new_M,p,m,B = min(options)
        A = [join(M,old,m,new) for old,new in zip(A,B)]
        M = new_M
        remaining.remove((p,m,B))
        steps.append([p,m,[len(b) for b in B],M,[len(a) for a in A]])
        if len(steps) >= limit:
            break
    return M,A,steps


def inspect(h, point):
    if point is None:
        return "identity",None
    U,V = point
    if U == 0 or V == 0:
        return "pole",None
    mu,t = 1+1/U,quad(U)/(U*V)
    if not (0<t<1 and mu>1):
        return "outside",None
    b,k = h*t,mu**3-1
    x,y,u,v = (1-t)/2,(mu-b)/2,(mu+b)/2,(1+t)/2
    r,c = ((3*mu*t+sign*(2*mu**3+1)*b)/(2*k) for sign in (-1,1))
    s,e = (((2+mu**3)*t+sign*3*mu*mu*b)/(2*k) for sign in (-1,1))
    roots = (x,y,u,v,r,s,c,e)
    W = ninth_poly(h,U,V)/(2*U*V)**3
    assert W == r**3+c**3-x**3
    if min(*roots,W)<=0:
        return "nonpositive",None
    if len(set(roots))!=8 or W in {a**3 for a in roots}:
        return "repeated",None
    z = cube_root(W)
    if z is not None:
        witness(square(((x,y,c),(u,v,e),(r,s,z))))
    cells = square(((x**3,y**3,c**3),(u**3,v**3,e**3),(r**3,s**3,W)))
    sums = {sum(line) for line in (*cells,*zip(*cells))}
    assert len(sums)==1
    return "positive_eight",dict(roots=list(map(str,roots)),ninth=str(W),common_sum=str(sums.pop()))


def multiple(h, P, n):
    if n < 0:
        P = P[0],-P[1]
    R = None
    for _ in range(abs(n)):
        R = add(h,R,P)
    return R


def main():
    primes = [p for p in range(7,1500,6) if all(p%d for d in range(2,isqrt(p)+1))]
    for rect,name in SEEDS:
        h,P = start(rect)
        rows = [r for p in primes if (r:=local(h,P,p)) is not None]
        M,A,steps = sieve(rows)
        print(json.dumps(dict(seed=name,rect=rect,h=str(h),mark=list(map(str,P)),
                              steps=steps,modulus=M,classes=A if sum(map(len,A))<=100 else
                              list(map(len,A)))),flush=True)
    rect,name = SEEDS[4]
    h,P = start(rect)
    Q2 = Q(103,36),Q(2107,396)
    T = h*h/(1-h*h),Q(0)
    best = None
    for j in (-2,-1,1,2):
        rows = [r for p in primes if (r:=local(h,P,p,Q2,j)) is not None]
        M,A,steps = sieve(rows)
        chosen = [next(row for row in rows if row[0]==p) for p,*_ in steps]
        counts = {}
        surviving = []
        J = multiple(h,Q2,j)
        for i in range(-6,7):
            B = add(h,multiple(h,P,i),J)
            for tr,R in enumerate((B,add(h,B,T))):
                status,evidence = inspect(h,R)
                counts[status] = counts.get(status,0)+1
                if i%M in A[tr]:
                    surviving.append([i,tr,status])
                if evidence is not None:
                    first = next((k for k,(_,m,S) in enumerate(chosen)
                                  if i%m not in S[tr]),len(steps))
                    control = (first,-abs(i),j,i,tr,evidence)
                    if best is None or control[:5]>best[:5]:
                        best = control
        print(json.dumps(dict(seed=name,second_mark=list(map(str,Q2)),j=j,
                              steps=steps,modulus=M,classes=A if sum(map(len,A))<=100 else
                              list(map(len,A)),checked_n=[-6,6],counts=counts,
                              survivors=surviving)),flush=True)
    if best:
        passed,_,j,i,tr,evidence = best
        print(json.dumps(dict(control=name,passed_before_first_obstruction=passed,
                              n=i,j=j,translated=tr,**evidence)),flush=True)


if __name__ == "__main__":
    main()

