#!/usr/bin/env python3
"""Balanced even-sextic Mumford combinations of two marked points."""

import json
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from sys import argv, set_int_max_str_digits

from cypari2 import Pari

from WitnessShiftGenusTwoContacts import project, roots, test_point


WORDS = [(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)]


def deg(p):
    return int(p.poldegree()) if p else -1


def coeffs(p):
    return [str(p.polcoef(i)) for i in range(deg(p)+1)]


def state(u,v,n):
    return dict(u=coeffs(u),v=coeffs(v),n=n)


def add_marks(x,F,P,R,m,n):
    a,b = P
    c,d = R
    if n<0:
        d = -d
    gap = c-a
    U = (x-a)**m*(x-c)**abs(n)
    if m==2:
        derivative = F.deriv().subst(x,a)/(2*b)
        V = b+derivative*(x-a)+(d-b-derivative*gap)/gap**2*(x-a)**2
    elif abs(n)==2:
        derivative = F.deriv().subst(x,c)/(2*d)
        V = d+derivative*(x-c)+(b-d+derivative*gap)/gap**2*(x-c)**2
    else:
        V = b+(d-b)/gap*(x-a)
    return U,V,-m-(abs(n) if n<0 else 0)


def reduce_mumford(x,F,A,U,V,n):
    trace = []
    while deg(U)>2 or not -1<=n<=1-deg(U):
        if deg(U)>2:
            W = V+U
            sign = 1
        else:
            sign = 1 if n>1-deg(U) else -1
            base = sign*(x**3-A)
            W = base+(V-base)%U
        assert (W-V)%U==0
        T = F-W*W
        quotient,remainder = T.divrem(U)
        assert not remainder and quotient
        lead = quotient.pollead()
        nextU = quotient/lead
        resultV = (-W)%nextU
        polePlus = deg(T)-3 if sign>0 else 3
        nextN = n+polePlus-deg(nextU)
        assert deg(nextU)<=2 and (F-resultV**2)%nextU==0
        trace.append(dict(lift=coeffs(W),lead=str(lead),sign=sign,result=state(nextU,resultV,nextN)))
        U,V,n = nextU,resultV,nextN
    return U,V,n,trace


def scan(band,i,pari):
    j,k = (j for j in range(3) if j!=i)
    alpha,beta = (band[0][j]**3-band[0][i]**3 for j in (j,k))
    A,B = (pari(str(a)) for a in (alpha+beta,alpha*beta))
    x = pari("x")
    F = (x**3-A)**2-4*B
    P,R = [tuple(pari(str(z)) for z in project(row,i,j,k,alpha,beta)) for row in band]
    assert P[0]!=R[0] and P[1] and R[1]
    result = []
    count = Counter()
    seen = set()
    for m,n in WORDS:
        U,V,N = add_marks(x,F,P,R,m,n)
        assert deg(V)<deg(U) and not (F-V*V)%U
        start = state(U,V,N)
        U,V,N,trace = reduce_mumford(x,F,A,U,V,N)
        count[f"degree_{deg(U)}"] += 1
        coefs = [Q(c) for c in coeffs(U)]
        coefs += [Q(0)] * (3-len(coefs))
        candidates = sorted(roots(*coefs))
        count["rational_support"] += len(candidates)
        for u in candidates:
            v = Q(str(V.subst(x,pari(str(u)))))
            for ordinate in {v,-v}:
                if (u,ordinate) in seen:
                    continue
                seen.add((u,ordinate))
                test_point(band,i,j,k,alpha,beta,u,ordinate,count)
        result.append(dict(word=[m,n],start=start,steps=trace,support=list(map(str,candidates))))
    return dict(denominator=i,counts=count,words=result)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    pari = Pari()
    first = json.loads(Path(argv[1]).read_text().splitlines()[0])
    band = tuple(tuple(map(Q,row)) for row in first["band"])
    selected = (0,1,2)
    print(json.dumps(dict(source=first["source"],axis=first["axis"],denominators=selected)),flush=True)
    for i in selected:
        print(json.dumps(scan(band,i,pari),sort_keys=True),flush=True)
