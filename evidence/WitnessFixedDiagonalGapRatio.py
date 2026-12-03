#!/usr/bin/env python3
"""Move diagonal sums on rational-lift elliptic curves with b/t fixed."""

import json
from collections import Counter
from fractions import Fraction as Q
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessDiagonalRatios import SEEDS as RECTANGLES
from WitnessFixedStepTriples import primitive
from WitnessGapJoin import square
from WitnessRationalSupport import witness


SEEDS = (((3449,4878,11112,11311),"R59"),((365,522,1272,1291),"R60")) + tuple(
    (r,f"R61-{i}") for i,r in enumerate(RECTANGLES,1)
)
MODULI = (7,9,13,19,31,37,43,61,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223)
CUBES = {p:{i**3%p for i in range(p)} for p in MODULI}


def coeffs(h):
    a = 1-h*h
    c = h*h
    return 9*a,9*(a-c),3*(a-3*c),-3*c


def cubic(h,u):
    a,b,c,d = coeffs(h)
    return ((a*u+b)*u+c)*u+d


def add(h,p,q):
    if p is None or q is None:
        return q if p is None else p
    x,y = p
    u,v = q
    a,b,c,_ = coeffs(h)
    if x==u:
        if y==-v:
            return None
        assert y==v
        slope = (3*a*x*x+2*b*x+c)/(2*y)
    else:
        slope = (v-y)/(u-x)
    w = (slope*slope-b)/a-x-u
    z = slope*(x-w)-y
    assert z*z==cubic(h,w)
    return w,z


def start(rect):
    x,y,u,v = rect
    assert x**3+v**3==y**3+u**3
    A = x+v
    mu,t,b = Q(y+u,A),Q(v-x,A),Q(u-y,A)
    h = b/t
    U = 1/(mu-1)
    C = (1-h*h)*U-h*h
    V = 3*C*U*t
    assert 0<h<1 and V*V==cubic(h,U)
    return h,(U,V)


def decode(h,ing):
    if ing is None:
        return None
    U,V = ing
    C = (1-h*h)*U-h*h
    if not U or not C:
        return None
    mu = 1+1/U
    t = abs(V/(3*C*U))
    b = h*t
    assert 3*t*t-3*mu*b*b==mu**3-1
    return mu,t,b


def first_rejection(x):
    return next((p for p in MODULI if x.numerator%p not in CUBES[p] or
                  x.denominator%p not in CUBES[p]),None)


def inspect(h,ing):
    q = decode(h,ing)
    if q is None:
        return "pole",None
    mu,t,b = q
    k = mu**3-1
    if not 0<t<1 or not 1<mu or not 0<k<3*t*t:
        return "outside",None
    # This is (2*k)^3 times the forced ninth value, so the two cube tests agree.
    Wnum = (54*mu**3+18*mu*(2*mu**3+1)**2*h*h)*t**3-k**3*(1-t)**3
    reject = first_rejection(Wnum)
    x,y,u,v = (1-t)/2,(mu-b)/2,(mu+b)/2,(1+t)/2
    r,c = ((3*mu*t+sign*(2*mu**3+1)*b)/(2*k) for sign in (-1,1))
    s,e = (((2+mu**3)*t+sign*3*mu*mu*b)/(2*k) for sign in (-1,1))
    roots = (x,y,u,v,r,s,c,e)
    W = Wnum/(2*k)**3
    assert W==r**3+c**3-x**3
    if min(*roots,W)<=0:
        return "nonpositive",None
    if len(set(roots))!=8 or W in {a**3 for a in roots}:
        return "repeated",None
    Z = cube_root(W) if reject is None else None
    if Z is not None:
        witness(square(((x,y,c),(u,v,e),(r,s,Z))))
    cells = square(((x**3,y**3,c**3),(u**3,v**3,e**3),(r**3,s**3,W)))
    sums = {sum(line) for line in (*cells,*zip(*cells))}
    assert len(sums)==1
    return "positive_eight",dict(mu=str(mu),t=str(t),b=str(b),obstruction=reject,
                                 least_primitive=min(primitive(roots)),roots=list(map(str,roots)),
                                 ninth=str(W),common_sum=str(sums.pop()))


def run():
    controls = []
    for rect,name in SEEDS:
        h,P = start(rect)
        T = h*h/(1-h*h),Q(0)
        assert not cubic(h,T[0])
        counts = Counter()
        roster = []
        prior = None
        for n in range(1,6):
            point = add(h,prior,P)
            for translate,U in ((False,point),(True,add(h,point,T))):
                status,data = inspect(h,U)
                counts[status] += 1
                entry = dict(n=n,translated=translate,status=status)
                if data:
                    entry.update(mu=data["mu"],obstruction=data["obstruction"])
                    controls.append((name,n,translate,data))
                roster.append(entry)
            prior = point
        print(json.dumps(dict(seed=name,rect=rect,h=str(h),counts=counts,roster=roster)),flush=True)
    # Compare local cubeness with the original mark on the same h-fiber.
    by_size = sorted(controls,key=lambda p: p[3]["least_primitive"])
    for name,n,tr,data in by_size:
        src = next((p[3] for p in controls if p[:3]==(name,1,False)),None)
        if src is None or data["mu"]==src["mu"]:
            continue
        W,W0=map(Q,(data["ninth"],src["ninth"]))
        unit = [p for p in MODULI if p!=9 and W.numerator%p and W.denominator%p
                and W0.numerator%p and W0.denominator%p]
        for p in unit:
            w = W.numerator*pow(W.denominator,-1,p)%p
            w0 = W0.numerator*pow(W0.denominator,-1,p)%p
            if (w in CUBES[p])!=(w0 in CUBES[p]):
                print(json.dumps(dict(control=name,n=n,translated=tr,modulus=p,source_residue=w0,
                                      moved_residue=w,source=src,moved=data)),flush=True)
                return


if __name__ == "__main__":
    set_int_max_str_digits(0)
    run()
