#!/usr/bin/env python3
"""Use every independent pairing of two positive rational cross profiles."""

import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from complete import cube_root_floor
from WitnessCoupledStepRatios import SYSTEMS, cube_root
from WitnessGapJoin import square
from WitnessRationalSupport import witness


MODULI = (7, 9, 13, 19, 31, 37, 43)
EXTRA = (61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199)
RESIDUES = {p: {x**3 % p for x in range(p)} for p in MODULI}


def canonical(G):
    rows = sorted(range(3), key=lambda i: G[i][0])
    cols = sorted(range(3), key=lambda j: G[0][j])
    pivot = G[rows[0]][cols[0]]
    ordered = tuple(tuple(G[i][j]/pivot for j in cols) for i in rows)
    return min(ordered, tuple(zip(*ordered)))


def inputs():
    known = set()
    rooted = {}
    for index in (13, 14):
        axes = [json.loads(line) for line in
                Path(f"WitnessCommonScaleJoin.{index}.scan.jsonl").read_text().splitlines()]
        for axis in axes[:2]:
            for r, u, _ in axis["profiles"]:
                r, u = Q(r), Q(u)
                shape = (u, u+1, u+1+r)
                for pos, pivot in enumerate(shape):
                    pair = tuple(x/pivot for j, x in enumerate(shape) if pos != j)
                    rooted.setdefault(pair, []).append((index, axis["axis"], str(r), pos))

        lo, hi, d, y, _ = SYSTEMS[index]
        lo, hi = tuple(a*d for a in lo), tuple(a*d for a in hi)
        R = (0, hi[0]**3-lo[0]**3, y**3-lo[1]**3)
        C = tuple(a**3-lo[0]**3 for a in lo)
        known.add(canonical(tuple(tuple(Q(lo[0]**3+r+c) for c in C) for r in R)))
    return rooted, known


def numerator(a, b):
    A, B, C, D = a.numerator, a.denominator, b.numerator, b.denominator
    return (A*D)**3 + (B*C)**3 - (B*D)**3


def scan():
    rooted, known = inputs()
    print(json.dumps(dict(rooted=[dict(roots=list(map(str, pair)), inputs=origins)
                                  for pair, origins in rooted.items()])), flush=True)
    keys = list(rooted)
    classes = Counter()
    eight = {}
    sieve = []
    for i, j in combinations(range(len(keys)), 2):
        a, b = keys[i], keys[j]
        Ns = [numerator(x, y) for x in a for y in b]
        if all(all(N % p in RESIDUES[p] for p in MODULI) for N in Ns):
            sieve.append([i, j])
        gx, gy = tuple(x**3 for x in (Q(1), *a)), tuple(y**3 for y in (Q(1), *b))
        grid = tuple(tuple(x+y-1 for x in gx) for y in gy)
        values = sum(grid, ())
        if min(values) <= 0:
            classes["nonpositive"] += 1
            continue
        if len(set(values)) < 9:
            classes["repeated"] += 1
            continue
        count = sum(all(N % p in RESIDUES[p] for p in MODULI) and cube_root_floor(N)**3 == N
                    for N in Ns)
        classes[str(count)] += 1
        if count >= 3:
            arranged = square(grid)
            assert len(set(map(sum, (*arranged, *zip(*arranged))))) == 1
            roots = tuple(tuple(cube_root(v) for v in row) for row in grid)
            assert sum(v is not None for row in roots for v in row) == count+5
            if count == 4:
                witness(square(roots))
            key = canonical(grid)
            eight.setdefault(key, dict(pair=[i, j], existing=key in known,
                                       grid=[list(map(str, row)) for row in grid]))
    print(json.dumps(dict(pivots=sum(map(len, rooted.values())), keys=len(keys),
                          pairs=len(keys)*(len(keys)-1)//2, classes=classes, sieve=sieve,
                          eight=list(eight.values()))), flush=True)


def refine(filename):
    with Path(filename).open() as source:
        profiles, summary = map(json.loads, source)
    roots = [tuple(map(Q, record["roots"])) for record in profiles["rooted"]]
    survivors = [(i, j, [numerator(a, b) for a in roots[i] for b in roots[j]])
                 for i, j in summary["sieve"]]
    moduli = list(MODULI)
    progression = [[43, len(survivors)]]
    for modulus in EXTRA:
        if not survivors:
            break
        allowed = {x**3 % modulus for x in range(modulus)}
        survivors = [(i, j, values) for i, j, values in survivors
                     if all(N % modulus in allowed for N in values)]
        moduli.append(modulus)
        progression.append([modulus, len(survivors)])
    masks = [(m, str(sum(1 << x for x in {r**3 % m for r in range(m)}))) for m in moduli]
    codes = [[[[pow(x.numerator, 3, m), pow(x.denominator, 3, m)]
               for x in pair] for m in moduli] for pair in roots]
    print(json.dumps(dict(progression=progression, masks=masks, codes=codes,
                          survivors=[[i, j] for i, j, _ in survivors])), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", metavar="SCAN")
    args = parser.parse_args()
    if args.refine is None:
        scan()
    else:
        refine(args.refine)
