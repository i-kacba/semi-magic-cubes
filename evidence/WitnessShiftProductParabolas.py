#!/usr/bin/env python3
"""Parabolic residuals on the cyclic product quotient of a two-gap band."""

import json
from fractions import Fraction as Q
from math import prod
from pathlib import Path
from sys import argv, set_int_max_str_digits

from cypari2 import Pari

from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessRationalSupport import witness


def quotient(row):
    return row[0]**3,prod(row)


def residual(H,K,P,R):
    x,v = P
    y,w = R
    d = y-x
    m = (3*x*x+2*(H+K)*x+H*K)/(3*v*v)
    n = (w-v-m*d)/d**2
    a = n**3
    b = 3*m*n*n+d*a
    c = 3*v*n*n+3*m*m*n+d*b
    e = 6*v*m*n+m**3-1+d*c
    assert 3*v*v*n+3*v*m*m-3*x-H-K == -d*e
    return (a,b,c,e),(v,m,n)


def places():
    return [p for p in range(2,450) if all(p%d for d in range(2,1+int(p**0.5)))]


def local_obstruction(cs):
    den = prod(q.denominator for q in cs)
    a,b,c,d = [int(q*den) for q in cs]
    return next((p for p in places() if a%p and all(((a*t+b)*t*t+c*t+d)%p for t in range(p))),None)


def scan(band, pari):
    H,K = (band[0][i]**3-band[0][0]**3 for i in (1,2))
    marks = list(map(quotient,band))
    branches = [(Q(0),Q(0)),(-H,Q(0)),(-K,Q(0))]
    result = []
    for i,P in enumerate(marks):
        for j,R in enumerate([marks[1-i],*branches]):
            coeffs,parabola = residual(H,K,P,R)
            p = local_obstruction(coeffs)
            if p is not None:
                result.append(dict(pivot=i,target=j,prime=p))
                continue
            polynomial = pari.Pol(pari([pari(str(q)) for q in coeffs]))
            assert polynomial != 0
            rational = [Q(str(r)) for r in pari.polrootsrat(polynomial)]
            tests = []
            for s in rational:
                x = P[0]+s
                if x<=0 or x in (marks[0][0],marks[1][0]):
                    tests.append("outside")
                    continue
                v,m,n = parabola
                T = v+m*s+n*s*s
                assert T**3 == x*(x+H)*(x+K)
                a,b = cube_root(x),cube_root(x+H)
                if a is None or b is None:
                    tests.append("noncube")
                    continue
                c = T/(a*b)
                assert c**3 == x+K
                row = (a,b,c)
                if len({*band[0],*band[1],*row})==9:
                    witness(square((*band,row)))
                tests.append("repeated")
            result.append(dict(pivot=i,target=j,roots=len(rational),tests=tests))
    return result


if __name__ == "__main__":
    set_int_max_str_digits(0)
    lines = [obj for line in Path(argv[1]).read_text().splitlines()
             if "band" in (obj:=json.loads(line))]
    pari = Pari()
    for i,rec in enumerate(lines[:2]):
        band = tuple(tuple(map(Q,row)) for row in rec["band"])
        print(json.dumps(dict(band=i,residuals=scan(band,pari)),sort_keys=True),flush=True)
