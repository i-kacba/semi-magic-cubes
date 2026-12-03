#!/usr/bin/env python3
"""Cubic contact on the three genus-two quotients of a marked two-row band."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessMovingBandCollisions import generated, rank_three
from WitnessMovingGapSlopes import charts
from WitnessRationalSupport import witness


def select(checkpoint):
    sources = json.loads(Path(checkpoint).read_text().splitlines()[0])["inputs"]
    for item in sources[:2]:
        for orientation, (_,_,marks,_) in enumerate(charts(tuple(map(tuple,item["roots"])))):
            band = next(b for b in generated(marks,Counter()) if rank_three(b))
            yield item["name"], orientation, band


def project(row, i, j, k, alpha, beta):
    t = row[i]**3
    return row[j]*row[k]/row[i], t-alpha*beta/t


def cubic(P, R, A, kind):
    u,v = P
    x,y = R
    d = x-u
    r = 3*u**2*(u**3-A)/v
    if kind:
        s = (15*u**4-6*A*u-r*r)/(2*v)
        t = (y-v-r*d-s*d*d)/d**3
    else:
        rx = 3*x**2*(x**3-A)/y
        s = (3*(y-v)/d-2*r-rx)/d
        t = (r+rx-2*(y-v)/d)/d**2
    return v-r*u+s*u*u-t*u**3, r-2*s*u+3*t*u*u, s-3*t*u, t


def residual(p,u,x,kind,D,E):
    d0,d1,d2,d3 = p
    if kind:
        m0,m1,m2,m3 = u**3*x, -u*u*(u+3*x), 3*u*(u+x), -(3*u+x)
    else:
        m0,m1,m2,m3 = u*u*x*x, -2*u*x*(u+x), u*u+4*u*x+x*x, -2*(u+x)
    c = 1-d3*d3
    b = -2*d3*d2-c*m3
    a = -2*d3*d1-d2*d2-c*m2-b*m3
    assert (D*D-d0*d0, -2*d0*d1, -2*d0*d2-d1*d1, 4*E-2*D-2*d0*d3-2*d1*d2) == (
        m0*a, m1*a+m0*b, m2*a+m1*b+m0*c, m3*a+m2*b+m1*c)
    return a,b,c


def roots(a,b,c):
    if not c:
        if b:
            return {-a/b}
        assert a != 0
        return set()
    d = b*b-4*a*c
    if d < 0:
        return set()
    n,m = isqrt(d.numerator),isqrt(d.denominator)
    if n*n!=d.numerator or m*m!=d.denominator:
        return set()
    r = Q(n,m)
    return {(-b+r)/(2*c),(-b-r)/(2*c)}


def test_point(band, i, j, k, alpha, beta, u, v, count):
    if u<=0:
        return
    t = (u**3-alpha-beta+v)/2
    if min(t,t+alpha,t+beta)<=0:
        return
    count["positive_lifts"] += 1
    x,y = cube_root(t),cube_root(t+alpha)
    if x is None or y is None:
        count["cube_tests_failed"] += 1
        return
    z = u*x/y
    assert z**3==t+beta
    row = tuple(dict(zip((i,j,k),(x,y,z),strict=True))[n] for n in range(3))
    if row in band:
        count["old_rows"] += 1
        return
    assert row[1]**3-row[0]**3==band[0][1]**3-band[0][0]**3
    assert row[2]**3-row[0]**3==band[0][2]**3-band[0][0]**3
    if len(set((*band[0],*band[1],*row)))==9:
        witness(square((*band,row)))
    count["repeated_roots"] += 1


def search(band, i):
    row = band[0]
    j,k = (n for n in range(3) if n!=i)
    alpha,beta = row[j]**3-row[i]**3,row[k]**3-row[i]**3
    A,D,E = alpha+beta,beta-alpha,-alpha
    marks = [project(r,i,j,k,alpha,beta) for r in band]+[(Q(0),D)]
    count = Counter()
    for P,R in combinations(marks,2):
        for flip in (False,True):
            R0 = (R[0],-R[1] if flip else R[1])
            for L,M,kind in ((P,R0,0),(P,R0,1),(R0,P,1)):
                count["labels"] += 1
                u,v = L
                x,y = M
                if u==x or not v or not y:
                    count["singular_contacts"] += 1
                    continue
                count["charts"] += 1
                p = cubic(L,M,A,kind)
                for w in roots(*residual(p,u,x,kind,D,E)):
                    if w==u or w==x:
                        continue
                    count["rational_residuals"] += 1
                    f = sum(c*w**m for m,c in enumerate(p))
                    assert f*f == (w**3-A)**2-4*alpha*beta
                    for ordinate in {f,-f}:
                        test_point(band,i,j,k,alpha,beta,w,ordinate,count)
    return count


if __name__ == "__main__":
    set_int_max_str_digits(0)
    saved = list(select(argv[1]))
    assert len(saved)==4
    grand = Counter()
    for source,axis,band in saved:
        stats = [search(band,i) for i in range(3)]
        for row in stats:
            grand.update(row)
        print(json.dumps(dict(source=source,axis=axis,band=[[str(x) for x in r] for r in band],
                              stats=stats),sort_keys=True),flush=True)
    print(json.dumps(dict(total=grand),sort_keys=True),flush=True)
