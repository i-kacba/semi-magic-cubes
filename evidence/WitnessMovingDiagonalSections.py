#!/usr/bin/env python3
"""Cut the moving diagonal quotient by a linear ninth-root equation."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import gcd

from WitnessCommonProduct import sqrt
from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessRationalSupport import witness


HEIGHT = 48
REPEAT_HEIGHT = 28
MARKS = (Q(1,5), Q(1,4), Q(1,3), Q(1,2), Q(2,3), Q(3,4), Q(4,5), Q(5,6))


def coeffs(t, slope):
    a = slope**3-t**3+3*t*t+21*t+1
    b = 18*t*(slope*slope+4-4*t*t)
    c = 54*t*(2*t*slope-5*t*t+1)
    return a,b,c


def quotient(t,k):
    return ((k**3+72*k*k+270*k+216)*t**3
            -3*k**3*t*t-(21*k**3+72*k*k+54*k)*t-k**3)


def roots(a,b,c):
    if not a:
        assert b
        return [-c/b]
    d = sqrt(b*b-4*a*c)
    if d is None:
        return []
    return sorted({(-b-d)/(2*a),(-b+d)/(2*a)})


def lift(t,k,z):
    if not k:
        return "equal_sums"
    if not t:
        return "diagonal"
    if k==3*t*t:
        return "coincident_off_diagonal"
    if not 0<k<3*t*t:
        return "outside"
    mu = cube_root(1+k)
    if mu is None:
        return "ratio_noncube"
    b = sqrt((3*t*t-k)/(3*mu))
    if b is None:
        return "discriminant_nonsquare"
    x,y,u,v = (1-t)/2,(mu-b)/2,(mu+b)/2,(1+t)/2
    r,c = ((3*mu*t+sign*(2*mu**3+1)*b)/(2*k) for sign in (-1,1))
    s,e = (((2+mu**3)*t+sign*3*mu*mu*b)/(2*k) for sign in (-1,1))
    w = z/(2*k)
    assert x**3+v**3==y**3+u**3
    assert s**3-r**3==y**3-x**3
    assert e**3-c**3==u**3-x**3
    assert w**3==r**3+c**3-x**3
    g = (x,y,u,v,r,s,c,e,w)
    if min(g)<=0:
        return "nonpositive"
    if len(set(g))!=9:
        return "repeated"
    witness(square(((x,y,c),(u,v,e),(r,s,w))))


def linear_sections():
    slopes = [Q(-1)]+[(5*t*t-1)/(2*t) for t in MARKS]
    ts = [Q(a,b) for b in range(2,HEIGHT+1) for a in range(1,b) if gcd(a,b)==1]
    for slope in slopes:
        counts = Counter()
        residuals = []
        for t in ts:
            for k in roots(*coeffs(t,slope)):
                z = 6*t+slope*k
                assert z**3==quotient(t,k)
                status = lift(t,k,z)
                counts[status] += 1
                residuals.append(dict(t=str(t),k=str(k),z=str(z),status=status))
        print(json.dumps(dict(slope=str(slope),t_count=len(ts),counts=counts,roots=residuals)),flush=True)


def residual(k,p,q):
    a3,a2,a1 = k**3+72*k*k+270*k+216,-3*k**3,-(21*k**3+72*k*k+54*k)
    t,z = p
    derivative = (3*a3*t+2*a2)*t+a1
    tangent = p==q
    a,b = (3*z*z,derivative) if tangent else (q[0]-t,q[1]-z)
    leading = b**3-a3*a**3
    if not leading:
        return None
    coefficient = 3*z*b*b-(3*a3*t+a2)*a*a if tangent else derivative*a-3*z*z*b
    u = -coefficient/leading
    point = t+a*u,z+b*u
    assert point[1]**3==quotient(point[0],k)
    return point


def repeated_sections():
    counts = Counter()
    ratios = 0
    marks = []
    for n in range(1,REPEAT_HEIGHT+1):
        for m in range(n+1, 2*n):
            if gcd(m,n)!=1 or m**3>=2*n**3:
                continue
            q = Q(m,n)
            k = q**6-1
            t = (2*q**3-1)/3
            f = lambda u: (u,(k+6)*u-k)
            p = f(t)
            starts = ((Q(0),-k),p,f((-2*q**3-1)/3))
            assert all(z**3==quotient(u,k) for u,z in starts)
            assert lift(p[0],k,p[1]) == "repeated"
            ratios += 1
            tangents = [residual(k,u,u) for u in starts]
            pts = tangents + [residual(k,p,u) if u is not None else None for u in tangents]
            pts += [residual(k,u,v) if u is not None and v is not None else None
                    for u,v in combinations_with_replacement(tangents,2)]
            for label,point in enumerate(pts):
                counts["operations"] += 1
                if point is None:
                    counts["at_infinity_or_undefined"] += 1
                    continue
                u,z = point
                status = lift(u,k,z) if 0<u<1 else ("diagonal" if not u else "outside")
                counts[status] += 1
                if status in ("discriminant_nonsquare","coincident_off_diagonal","repeated"):
                    marks.append(dict(q=str(q),operation=label,t=str(u),k=str(k),z=str(z),status=status))
    print(json.dumps(dict(experiment="repeated_row_seed",height=REPEAT_HEIGHT,ratios=ratios,
                          counts=counts,first_physical_window=marks[:2])),flush=True)


if __name__ == "__main__":
    linear_sections()
    repeated_sections()
