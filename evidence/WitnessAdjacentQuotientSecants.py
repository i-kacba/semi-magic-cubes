#!/usr/bin/env python3
"""Intersect rational secants through the section on nearby quotient fibres."""

from collections import Counter
from fractions import Fraction as Q
from math import gcd,isqrt
from sys import set_int_max_str_digits
import json

from WitnessGapJoin import square
from WitnessRationalSupport import witness


def qsqrt(x):
    if x < 0:
        return None
    n,d = isqrt(x.numerator),isqrt(x.denominator)
    return Q(n,d) if n*n==x.numerator and d*d==x.denominator else None


def coeffs(m):
    K,C = m**3-1,m**3+2
    z = -m*K/2
    c1 = 3*m*m*K*(2*C*C-K*K)/4
    c2 = -3*m*K**3/2
    c3 = 18*m**3*C*C+54*m**6-K**3
    return z,c1,c2,c3


def residual(m,h):
    z,c1,c2,c3 = coeffs(m)
    l = h*c1/(3*z*z)
    return l**3-c3,3*z*l*l-c2,3*z*z*l-c1,z,l


def third(x1,y1,x2,y2):
    dx,dy = x2-x1,y2-y1
    k = 3*(y1*y1*dy-x1*x1*dx)/(dy**3-dx**3)
    return -(y1+k*dy),-(x1+k*dx)


def lift(m,u,z,stats):
    x,y = m/2+u,m/2-u
    r = qsqrt(3*(4*(x**3+y**3)-1))
    if r is None:
        stats["nonsquare_lift"] += 1
        return
    stats["square_lift"] += 1
    c,d = (1+r/3)/2,(1-r/3)/2
    assert x**3+y**3==c**3+d**3
    p,q = third(x,c,-y,-d)
    t,v = third(x,d,-y,-c)
    z /= m**3-1
    roots = ((x,c,t),(d,y,v),(p,q,z))
    vals = tuple(tuple(a**3 for a in row) for row in roots)
    assert all(vals[i][j]+vals[0][0]==vals[i][0]+vals[0][j]
               for i in range(3) for j in range(3))
    flat = [a for row in roots for a in row]
    if min(flat)>0 and len(set(flat))==9:
        witness(square(roots))


def main():
    set_int_max_str_digits(0)
    fibres = [Q(i,j) for j in range(9,21) for i in range(1,j)
              if gcd(i,j)==1 and 7*j<=10*i and 5*i<=4*j]
    slopes = [Q(i,j) for j in range(1,9) for i in range(-8,9)
              if gcd(i,j)==1 and i!=j]
    total = Counter()
    control = None
    for m in fibres:
        stats = Counter()
        for h in slopes:
            stats["labels"] += 1
            A,B,C,z,l = residual(m,h)
            if A==0:
                stats["linear"] += 1
                assert B
                us = [-C/B]
            else:
                disc = B*B-4*A*C
                if disc<0:
                    stats["negative"] += 1
                    continue
                rr = qsqrt(disc)
                if rr is None:
                    stats["nonsquare"] += 1
                    if control is None and 0<abs(h)<1:
                        control = dict(mu=str(m),slope=str(h),disc=str(disc))
                    continue
                stats["square"] += 1
                us = sorted({(-B+rr)/(2*A),(-B-rr)/(2*A)})
            for u in us:
                assert u and A*u*u+B*u+C==0
                stats["quotient_points"] += 1
                lift(m,u,z+l*u,stats)
        total.update(stats)
        print(json.dumps(dict(mu=str(m),stats=stats)),flush=True)
    print(json.dumps(dict(fibres=len(fibres),slope_ratios=len(slopes),total=total,control=control)),flush=True)


if __name__=="__main__":
    main()
