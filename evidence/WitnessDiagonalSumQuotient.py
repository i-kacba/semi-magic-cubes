#!/usr/bin/env python3
"""Quotient by transposing the rectangle while retaining its two diagonal sums."""

import json
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from sys import set_int_max_str_digits

import sympy as sp

from WitnessCommonProduct import sqrt
from WitnessCubeClassJoin import cube_root
from WitnessFixedStepTriples import primitive
from WitnessGapJoin import square
from WitnessMovingWeight import rational_chord
from WitnessRationalSupport import witness


A, B = 12, 13
K = B**3-A**3
H = 2*B**3+A**3
J = 3*A*A*B
P = Q(A,2),-Q(A*K,2)


def product(x):
    return (K+3*A*x*(A-x))/(3*B)


def value(x):
    n = J*x+B*K
    s = H*B-2*n
    p = H*H*product(x)-H*B*n+n*n
    return s**3-3*s*p-(K*x)**3


def coefficients():
    x = sp.Symbol("x")
    f = sp.Poly(value(x),x)
    assert f.degree()==3 and sp.gcd(f,f.diff()).degree()==0
    return tuple(int(f.nth(j)) for j in range(4))


def third(p,q,f):
    x,z = p
    a,b = q[0]-x,q[1]-z
    if p == q:
        a = 3*z*z
        b = f[1]+2*f[2]*x+3*f[3]*x*x
        l = 0
    else:
        l = 3*z*z*b-(f[1]+2*f[2]*x+3*f[3]*x*x)*a
    n = b**3-f[3]*a**3
    if not n:
        return None
    c = 3*z*b*b-(f[2]+3*f[3]*x)*a*a
    t = -c/n if p == q else l/n
    r = (x+a*t,z+b*t)
    assert r[1]**3==value(r[0])
    return r


def advance(pool,f):
    return {r for p,q in combinations_with_replacement(sorted(pool),2)
            if (r:=third(p,q,f)) is not None}


def physical(x,b,z=None):
    v,y,u = A-x,(B-b)/2,(B+b)/2
    assert x**3+v**3==y**3+u**3
    s,r = rational_chord((y,x),(v,u),(True,True))
    e,c = rational_chord((u,x),(v,y),(True,True))
    W = r**3+c**3-x**3
    assert W==value(x)/K**3
    roots = (x,y,u,v,r,s,c,e)
    if min(*roots,W)<=0:
        return "nonpositive",None
    if len(set(roots))!=8 or W in {a**3 for a in roots}:
        return "repeated",None
    vals = ((x**3,y**3,c**3),(u**3,v**3,e**3),(r**3,s**3,W))
    arranged = square(vals)
    totals = [sum(t) for t in (*arranged,*zip(*arranged))]
    assert len(set(totals))==1
    t = Q(z,K) if z is not None else cube_root(W)
    if t is not None:
        witness(square(((x,y,c),(u,v,e),(r,s,t))))
    return "positive_eight",dict(roots=list(map(str,roots)),steps=[str(y-x),str(v-u)],
                                ninth=str(W),common_sum=str(totals[0]),least_primitive=min(primitive(roots)))


def inspect(p):
    x,z = p
    d = B*B-4*product(x)
    if not (0<x<A and 0<z):
        return "outside",str(d)
    b = sqrt(d)
    if b is None:
        return "no_square",str(d)
    return physical(x,b,z)[0],str(d)


def run():
    f = coefficients()
    assert P[1]**3==value(P[0])
    points = {P}
    print(json.dumps(dict(diagonal_sums=[A,B],K=K,coefficients=f,seed=list(map(str,P)))),flush=True)
    for level in range(1,5):
        fresh = advance(points,f)-points
        points |= fresh
        found = [dict(x=str(x),z=str(z),status=s,discriminant=d)
                 for x,z in sorted(fresh) for s,d in [inspect((x,z))]]
        print(json.dumps(dict(round=level,fresh=len(fresh),points=found)),flush=True)
    fresh = {r for p in points if (r:=third(P,p,f)) is not None} - points
    print(json.dumps(dict(round="anchored",fresh=len(fresh),
                          points=[dict(x=str(x),z=str(z),status=s,discriminant=d)
                                  for x,z in sorted(fresh) for s,d in [inspect((x,z))]])),flush=True)
    m = Q(-7,3)
    delta = -(390*m+912)/(39*m*m-144)
    print(json.dumps(dict(control=physical(Q(17,6)+delta,5+m*delta))),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    run()
