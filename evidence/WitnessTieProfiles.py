#!/usr/bin/env python3
"""Search opposite-parity score ratios and test the tied grid fibre."""

import json
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import gcd

from WitnessCoupledStepRatios import cube_root
from WitnessGapJoin import square
from WitnessRationalSupport import witness


BOUND = 16


def fractions():
    return sorted(Q(a,b) for b in range(2,BOUND+1) for a in range(1,b) if gcd(a,b)==1)


def third_cube(r,s):
    R,S = r**3,s**3
    return (2-R-S)/(1-R*S)


def lift(scores, axes):
    for r,s,t in set(permutations(scores)):
        R,S = 1/r**3,s**3
        if R in (0,1) or S in (0,1,R):
            continue
        T = R*(1-S)/(1-R)
        L = (1-R)**2/(R*(R-S))
        assert 1-T*L == t**3
        for a in axes:
            X = 1-a**3
            if not X:
                continue
            Z = L/X
            values = (1-T*X,1-Z,1-T*Z)
            if min(values)<=0:
                continue
            roots = tuple(cube_root(v) for v in values)
            if any(root is None for root in roots):
                continue
            b,c,d = roots
            A,B = (Q(1),1/a,1/b),(Q(1),1/c,1/d)
            V = tuple(tuple(x**3+y**3-1 for x in A) for y in B)
            if min(sum(V,()))<=0 or len(set(sum(V,())))!=9:
                continue
            G = tuple(tuple(cube_root(v) for v in row) for row in V)
            if all(x is not None for x in sum(G,())):
                witness(square(G))


def main():
    F = fractions()
    profiles = set()
    tests = 0
    for a,b in combinations_with_replacement(F,2):
        for r,s in ((a,b),(1/a,1/b)):
            tests += 1
            C = third_cube(r,s)
            if 0<C and (t := cube_root(C)) is not None:
                assert r**3+s**3+t**3 == 2+(r*s*t)**3
                profiles.add(tuple(sorted((r,s,t))))
    for profile in profiles:
        lift(profile, set(F)|{1/r for r in F})
    print(json.dumps(dict(bound=BOUND, ratios=len(F), tests=tests,
                          profiles=[list(map(str,p)) for p in sorted(profiles)])))


if __name__ == '__main__':
    main()
