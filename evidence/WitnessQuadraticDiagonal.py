#!/usr/bin/env python3
"""Hermite parabolas on the moving diagonal quotient."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations

import sympy as sp

from WitnessMovingDiagonalSections import lift, quotient, residual


RATIOS = (Q(11,10), Q(9,8), Q(8,7), Q(7,6), Q(6,5), Q(5,4))
T = sp.Symbol("t")


def marks(q):
    k = q**6-1
    ts = (Q(0),(2*q**3-1)/3,(-2*q**3-1)/3)
    starts = [(t,(k+6)*t-k) for t in ts]
    points = starts + [residual(k,p,p) for p in starts]
    assert all(p is not None and p[1] and p[1]**3==quotient(p[0],k) for p in points)
    return k,points


def parabola(k,p,q):
    t,z = p
    u,w = q
    a3,a2,a1 = k**3+72*k*k+270*k+216,-3*k**3,-(21*k**3+72*k*k+54*k)
    eta = ((3*a3*t+2*a2)*t+a1)/(3*z*z)
    bend = (w-z-eta*(u-t))/(u-t)**2
    return sp.Poly(z+eta*(T-t)+bend*(T-t)**2,T)


def interval_add(a,b):
    return a[0]+b[0],a[1]+b[1]


def interval_scale(a,c):
    return (a[0]*c,a[1]*c) if c>=0 else (a[1]*c,a[0]*c)


def interval_eval(poly,t):
    lo,hi = t
    value = (Q(0),Q(0))
    for c in map(Q,poly.all_coeffs()):
        corners = [u*v for u in value for v in (lo,hi)]
        value = (min(corners)+c,max(corners)+c)
    return value


def b_bracket(q,k,t):
    d0,d1 = ((3*u*u-k)/(3*q*q) for u in t)
    if d0<=0:
        return None
    step = 10**12
    lo = int(sp.integer_nthroot((d0*step**2).numerator//(d0*step**2).denominator,2)[0])
    hi = int(sp.integer_nthroot((d1*step**2).numerator//(d1*step**2).denominator,2)[0])+1
    out = Q(lo,step),Q(hi,step)
    assert out[0]**2<=d0<=d1<=out[1]**2
    return out


def open_window(q,k,poly,t):
    if not 0<t[0]<=t[1]<1:
        return None
    b = b_bracket(q,k,t)
    if b is None:
        return None
    mu = q*q
    unit = (Q(1),Q(1))
    const = (mu,mu)
    x,y,u,v = (
        interval_scale(interval_add(unit,interval_scale(t,-1)),Q(1,2)),
        interval_scale(interval_add(const,interval_scale(b,-1)),Q(1,2)),
        interval_scale(interval_add(const,b),Q(1,2)),
        interval_scale(interval_add(unit,t),Q(1,2)),
    )
    R,C = [interval_scale(interval_add(interval_scale(t,3*mu),
                          interval_scale(b,sgn*(2*mu**3+1))),1/(2*k)) for sgn in (-1,1)]
    S,E = [interval_scale(interval_add(interval_scale(t,2+mu**3),
                          interval_scale(b,sgn*3*mu**2)),1/(2*k)) for sgn in (-1,1)]
    w = interval_scale(interval_eval(poly,t),1/(2*k))
    ordered = sorted((x,y,u,v,R,S,C,E,w))
    if ordered[0][0]<=0 or any(a[1]>=b0[0] for a,b0 in zip(ordered,ordered[1:])):
        return None
    return b,ordered


def run():
    selection = []
    for q in RATIOS:
        k,points = marks(q)
        counts = Counter()
        for i,j in permutations(range(len(points)),2):
            p,r = points[i],points[j]
            counts["ordered_pairs"] += 1
            if p[0]==r[0]:
                counts["equal_abscissa"] += 1
                continue
            h = parabola(k,p,r)
            if h.degree()!=2:
                counts["line"] += 1
                continue
            F = sp.Poly(h.as_expr()**3-quotient(T,k),T)
            divisor = sp.Poly((T-p[0])**2*(T-r[0]),T)
            G = F.exquo(divisor)
            integrals = G.clear_denoms(convert=True)[1].primitive()[1]
            windows = []
            for (lo,hi),_ in G.intervals(eps=sp.Rational(1,10**11)):
                interval = Q(lo),Q(hi)
                region = open_window(q,k,h,interval)
                if region is not None:
                    windows.append((interval,*region))
            if not windows:
                continue
            counts["positive_sections"] += 1
            exact = []
            for rr in G.ground_roots():
                t = Q(rr)
                status = lift(t,k,Q(h.eval(rr))) if 0<t<1 else "outside"
                exact.append([str(t),status])
                counts["rational_residuals"] += 1
            selection.append(dict(ratio=str(q),pair=[i,j],coeffs=[int(a) for a in integrals.all_coeffs()],
                                  windows=len(windows),rational=exact,
                                  first_window=[list(map(str,w)) for w in windows[0][:2]]))
        print(json.dumps(dict(ratio=str(q),counts=counts)),flush=True)
    for s in selection:
        print(json.dumps(s),flush=True)
    print(json.dumps(dict(selected=len(selection))),flush=True)


if __name__ == "__main__":
    run()
