#!/usr/bin/env python3
"""Search the conic chart of the R59 double cover by exact cube classes."""

import json
from collections import Counter
from fractions import Fraction as Q
from math import gcd

from WitnessCubeClassJoin import cube_root
from WitnessDiagonalSumQuotient import physical, value
from WitnessMovingWeight import rational_chord


HEIGHT = 64
COEFFS = (
    867684984572635877376, 2714382111092706063360, 3544767597241772328960,
    2456568788034236616000, 960033993888131360640, 198990194078876178420,
    17198445927621702367,
)
MODULI = (9, 19, 31, 37, 43, 61, 73, 79, 97, 103, 109, 127,
          139, 151, 157, 163, 181, 193, 199, 211)


def chart(m, n):
    h = 39*m*m-144*n*n
    j = -(390*m+912*n)
    return Q(17, 6)+Q(n*j,h), 5+Q(m*j,h), 2*h


def form(m, n, modulus=None):
    acc, scale = COEFFS[-1], 1
    for c in reversed(COEFFS[:-1]):
        scale *= n
        acc = m*acc+c*scale
        if modulus:
            acc %= modulus
            scale %= modulus
    return acc


def projective_classes(p, k):
    modulus = p**k
    cubes = {z**3 % modulus for z in range(modulus)}
    return [sum(form(a,1,modulus) in cubes for a in range(modulus)),
            sum(form(1,b,modulus) in cubes for b in range(0,modulus,p))]


def run():
    extra = [(2, 4), (3, 2), (3, 3), (3, 4), (7, 2), (7, 3), (13, 2), (67, 2)]
    local = [(p,k,*projective_classes(p,k)) for p,k in extra]
    print(json.dumps(dict(local_projective=local)), flush=True)
    cubes = [{z**3%p for z in range(p)} for p in MODULI]
    box = [(1,0)] + [(m,n) for n in range(1,HEIGHT+1) for m in range(-HEIGHT,HEIGHT+1)
                    if gcd(m,n)==1]
    counts = Counter()
    exact = []
    control = None
    for m,n in box:
        x,b,L = chart(m,n)
        N = form(m,n)
        assert value(x)*L**3 == N
        depths = [N%p in C for p,C in zip(MODULI,cubes)]
        depth = next((i for i,d in enumerate(depths) if not d),len(depths))
        counts["parameters"] += 1
        counts["local_pass"] += (depth == len(depths))
        if depth == len(depths):
            root = cube_root(Q(N))
            exact.append(dict(slope=[m,n],root=None if root is None else str(root)))
        else:
            root = None
        if not (0 < x < 6 and b != 0):
            continue
        counts["positive_rectangle"] += 1
        # A local rejection suffices unless the parameter can improve the control.
        score = (depth, sum(depths), -max(abs(m),n), -n, -m)
        if root is None and (control is not None and score <= control[0]):
            continue
        status, grid = physical(x, abs(b), Q(root,L) if root is not None else None)
        if status == "positive_eight" and (m,n) != (-7,3):
            control = score, dict(slope=[m,n], prefix=depth, passed=sum(depths), **grid)
    print(json.dumps(dict(height=HEIGHT, moduli=MODULI, counts=counts, exact=exact,
                          control=None if control is None else control[1])), flush=True)


if __name__ == "__main__":
    run()
