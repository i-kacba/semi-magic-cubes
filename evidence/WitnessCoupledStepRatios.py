#!/usr/bin/env python3
"""Intersect exact root-step lifts on both axes of two fixed gap systems."""

import argparse
import json
from fractions import Fraction as Q
from math import gcd, isqrt

from complete import cube_root_floor
from WitnessGapJoin import square
from WitnessRationalSupport import witness


BOUND = 32
SYSTEMS = {
    13: ((29, 60, 288), (92, 99, 291), 7, 15012, 15024),
    14: ((23, 60, 116), (95, 102, 134), 1677, 606836, 612524),
}


def cube_root(v):
    a, d = cube_root_floor(v.numerator), cube_root_floor(v.denominator)
    if a**3 == v.numerator and d**3 == v.denominator:
        return Q(a, d)


def slope(row):
    a, b, c = row
    r = Q(c-b, b-a)
    return r.numerator, r.denominator


def roster(H, K, marks):
    domain = {(p, q) for p in range(1, BOUND+1) for q in range(1, BOUND+1) if gcd(p, q) == 1}
    domain.update(map(slope, marks))
    window, squares, cubical, starts = 0, [], [], set()
    for p, q in sorted(domain):
        v = q+p
        if not (H*v < K*q and K*q**3 < H*v**3):
            continue
        window += 1
        D = 12*H*K*v*q*p**2 - 3*(H*v**2-K*q**2)**2
        y = isqrt(D)
        if y**2 != D:
            continue
        for root in (y, -y):
            u = Q(root-3*(K*q*q-H*v*v), 6*(K*q-H*v))
            if u <= 0:
                continue
            scale = H / ((u+q)**3-u**3)
            assert scale*((u+v)**3-u**3) == K
            squares.append([p, q, str(scale)])
            t = cube_root(scale)
            if t is not None:
                x = u*t
                assert (x+q*t)**3-x**3 == H and (x+v*t)**3-x**3 == K
                cubical.append([p, q, str(x)])
                starts.add(x**3)
    return dict(domain=len(domain), window=window, squares=squares,
                cubical=cubical, starts=sorted(starts))


def search(index):
    lo, hi, d, y, z = SYSTEMS[index]
    lo, hi = tuple(a*d for a in lo), tuple(a*d for a in hi)
    H, K = (lo[j]**3-lo[0]**3 for j in (1, 2))
    V, W = hi[0]**3-lo[0]**3, y**3-lo[1]**3
    assert hi[1]**3-hi[0]**3 == H and hi[2]**3-hi[0]**3 == K
    assert z**3-lo[2]**3 == W and 0 < V < W
    R, C = (0, V, W), (0, H, K)
    row = roster(H, K, (lo, hi))
    col = roster(V, W, ((lo[1], hi[1], y), (lo[2], hi[2], z)))
    left = {x-r for x in row.pop("starts") for r in R if x > r}
    right = {x-c for x in col.pop("starts") for c in C if x > c}
    joins = []
    for T in sorted(left & right):
        values = tuple(tuple(T+r+c for c in C) for r in R)
        arranged = square(values)
        assert len(set(map(sum, (*arranged, *zip(*arranged))))) == 1
        roots = tuple(tuple(cube_root(v) for v in row) for row in values)
        count = sum(x is not None for line in roots for x in line)
        distinct = len(set(sum(values, ()))) == 9
        joins.append(dict(base=str(T), cubical_cells=count, distinct=distinct))
        if count == 9 and distinct:
            witness(square(roots))
    print(json.dumps(dict(system=index, scale=d, H=H, K=K, V=V, W=W, row=row, col=col,
                          row_bases=sorted(map(str, left)), col_bases=sorted(map(str, right)),
                          known_base=lo[0]**3, joins=joins)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("system", type=int, choices=SYSTEMS)
    search(parser.parse_args().system)
