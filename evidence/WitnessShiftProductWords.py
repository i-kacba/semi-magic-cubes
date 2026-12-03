#!/usr/bin/env python3
"""Signed products of marked points on the cyclic three-cube quotient."""

import json
from collections import Counter
from fractions import Fraction as Q
from math import prod
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessRationalSupport import witness


def residual(H, K, P, R):
    x, v = P
    y, w = R
    if y == x:
        if w != v or not v:
            return None
        m = (3*x*x+2*(H+K)*x+H*K)/(3*v*v)
    else:
        m = (w-v)/(y-x)
    if m == 1:
        return None
    c = v-m*x
    z = (3*m**2*c-H-K)/(1-m**3)-x-y
    product = m*z+c
    assert product**3 == z*(z+H)*(z+K)
    return z, product


def small_obstruction(t):
    for p in (7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97):
        if t.denominator % p:
            residue = t.numerator*pow(t.denominator, -1, p) % p
            if residue not in {x**3 % p for x in range(p)}:
                return dict(prime=p, num=t.numerator % p, den=t.denominator % p, residue=residue)
    return None


def scan(band):
    H, K = (band[0][i]**3-band[0][0]**3 for i in (1, 2))
    P, R = [(row[0]**3, prod(row)) for row in band]
    count = Counter()
    control = None
    for O in ((Q(0), Q(0)), (-H, Q(0)), (-K, Q(0))):
        def neg(p):
            return residual(H, K, O, p) if p is not None else None

        def add(p, r):
            return neg(residual(H, K, p, r)) if p is not None and r is not None else None

        for i, (p, r) in enumerate(((P, R), (R, P))):
            for m in (1, 2):
                mp = p if m == 1 else add(p, p)
                for flip in (False, True):
                    count["labels"] += 1
                    s = add(mp, neg(r) if flip else r)
                    if s is None:
                        count["outside_charts"] += 1
                        continue
                    t, v = s
                    if t <= 0 or t in (P[0], R[0]):
                        continue
                    count["positive_new"] += 1
                    a, b = cube_root(t), cube_root(t+H)
                    if a is not None and b is not None:
                        c = v/(a*b)
                        assert c**3 == t+K
                        row = (a,b,c)
                        if len(set((*band[0], *band[1], *row))) == 9:
                            witness(square((*band, row)))
                        count["repeated_roots"] += 1
                        continue
                    count["noncubes"] += 1
                    br, cr = cube_root((t+H)/t), cube_root((t+K)/t)
                    if br is not None and cr is not None:
                        count["common_class"] += 1
                        if control is None or t.numerator.bit_length()+t.denominator.bit_length() < control[0]:
                            control = (t.numerator.bit_length()+t.denominator.bit_length(),
                                       dict(origin=str(O[0]), reversed=i, multiplier=m,
                                            minus=flip, start=str(t), ratios=[str(br), str(cr)],
                                            obstruction=small_obstruction(t)))
    return dict(counts=count, control=None if control is None else control[1])


if __name__ == "__main__":
    set_int_max_str_digits(0)
    for i, item in enumerate(map(json.loads, Path(argv[1]).read_text().splitlines())):
        if "band" in item:
            band = tuple(tuple(map(Q, row)) for row in item["band"])
            print(json.dumps(dict(band=i, **scan(band)), sort_keys=True), flush=True)
