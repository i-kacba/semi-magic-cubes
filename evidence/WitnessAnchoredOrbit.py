#!/usr/bin/env python3
"""Extend each R44 source line by an anchored chord word on each gap."""

import json
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCoupledStepRatios import cube_root
from WitnessGapJoin import square
from WitnessRationalSupport import witness
from WitnessIndependentAxes import MODULI, EXTRA


MODS = (*MODULI, *EXTRA)
RESIDUES = {p: {r**3 % p for r in range(p)} for p in MODS}


def tangent(y, x):
    a, b = x*x, y*y
    lead = a**3-b**3
    score = 3*(y*a*a-x*b*b)
    return -x*lead+score*b, -y*lead+score*a, lead


def secant(y, x, point):
    Y, X, T = point
    a, b = Y-y*T, X-x*T
    lead = a**3-b**3
    score = 3*(y*y*a-x*x*b)*T
    return -x*lead-score*b, -y*lead-score*a, lead


def word(y, x, mod=None):
    def reduce(P):
        if mod is not None:
            return tuple(v % mod for v in P)
        d = gcd(*P)
        return tuple(v//d for v in P) if d else P

    P = reduce(tangent(y, x))
    for level in range(2, 7):
        yield P
        if level < 6:
            P = reduce(secant(y, x, P))


def source_lines():
    for i in (13, 14):
        axes = [json.loads(row) for row in
                Path(f"WitnessCommonScaleJoin.{i}.scan.jsonl").read_text().splitlines()]
        for axis in axes[:2]:
            for r, u, _ in axis["profiles"]:
                r, u = Q(r), Q(u)
                shape = (u, u+1, u+1+r)
                d = lcm(*(x.denominator for x in shape))
                yield tuple(int(x*d) for x in shape)


def gap_tests(row, i, j):
    k = 3-i-j
    y, x = row[j], row[i]
    gap = row[k]**3-x**3
    survivors = {(n, reflected) for n in range(2, 7) for reflected in (False, True)}
    for mod in MODS:
        for n, (Y, X, T) in enumerate(word(y % mod, x % mod, mod), 2):
            for refl, base in ((False, X), (True, -Y)):
                if (base**3 + (gap % mod)*T**3) % mod not in RESIDUES[mod]:
                    survivors.discard((n, refl))
        if not survivors:
            break
    return survivors


def scan():
    rows = list(source_lines())
    report, total_positive, total_forced, joined = [], 0, 0, 0
    for index, row in enumerate(rows):
        lifts = {tuple(map(Q, row))}
        survivors = []
        for i,j in combinations(range(3), 2):
            k = 3-i-j
            rest = gap_tests(row, i, j)
            for n, (Y,X,T) in enumerate(word(row[j], row[i]), 2):
                if T == 0:
                    break
                yl, xl = Q(Y,T), Q(X,T)
                assert yl**3-xl**3 == row[j]**3-row[i]**3
                for refl, (a,b) in ((False, (yl,xl)), (True, (-xl,-yl))):
                    if min(a,b) <= 0:
                        continue
                    total_positive += 1
                    forced = b**3+row[k]**3-row[i]**3
                    if forced <= 0:
                        continue
                    total_forced += 1
                    if (n,refl) not in rest:
                        continue
                    root = cube_root(forced)
                    survivors.append([i,j,n,refl,root is not None])
                    if root is not None:
                        line = [None]*3
                        line[i], line[j], line[k] = b,a,root
                        assert len({line[c]**3-row[c]**3 for c in range(3)}) == 1
                        lifts.add(tuple(line))
            report.append(dict(seed=index, gap=[i,j], residues=sorted(rest)))
        anchor = tuple(map(Q,row))
        for a,b in combinations(lifts-{anchor}, 2):
            grid = square([anchor,a,b])
            totals = [sum(v**3 for v in line) for line in (*grid,*zip(*grid))]
            assert len(set(totals)) == 1
            joined += 1
            if len(set(sum(grid, ()))) == 9:
                witness(grid)
        if survivors:
            print(json.dumps(dict(seed=index, positive_survivors=survivors,
                                  new_lines=[list(map(str,k)) for k in sorted(lifts-{anchor})])), flush=True)
    print(json.dumps(dict(seeds=len(rows), signed_words=len(rows)*30, positive=total_positive,
                          positive_forced=total_forced, joins=joined, rows=rows, residues=report)), flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    scan()
