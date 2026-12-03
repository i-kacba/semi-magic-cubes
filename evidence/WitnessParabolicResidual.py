#!/usr/bin/env python3
"""One Hermite parabola round on both discriminant quartics."""

import argparse
import json
from fractions import Fraction as Q
from itertools import product
from math import isqrt

from WitnessCoupledStepRatios import SYSTEMS, cube_root, slope
from WitnessGapJoin import square
from WitnessRationalSupport import witness


def quartic(H, K, r):
    return 12*H*K*(1+r)*r*r - 3*(H*(1+r)**2-K)**2


def derivative(H, K, r):
    return 12*H*K*(3*r*r+2*r) - 12*H*(1+r)*(H*(1+r)**2-K)


def marked(H, K, row):
    p, q = slope(row)
    D = 12*H*K*q*(p+q)*p*p - 3*(H*(p+q)**2-K*q*q)**2
    y = isqrt(D)
    assert y*y == D and y > 0
    return Q(p, q), Q(y, q*q)


def residual(H, K, first, second):
    x, y = first
    z, w = second
    assert y*y == quartic(H, K, x) and w*w == quartic(H, K, z)
    if x == z or y == 0:
        return "degenerate interpolation", None
    m = derivative(H, K, x)/(2*y)
    a = (w-y-m*(z-x))/(z-x)**2
    A = a*a+3*H*H
    B = 2*m*a-12*H*(K-H)+12*H*H*x
    if A == 0:
        return "identical component" if B == 0 else "infinity", None
    r = x-B/A-(z-x)
    s = y+m*(r-x)+a*(r-x)**2
    assert s*s == quartic(H, K, r)
    return "finite", (r, s)


def scale_at(H, K, r, s):
    v = 1+r
    if not (r > 0 and H*v < K and K < H*v**3):
        return None
    a = (abs(s)-3*(K-H*v**2))/(6*(K-H*v))
    assert a > 0
    scale = H/((a+1)**3-a**3)
    assert scale*((a+v)**3-a**3) == K
    return a, scale


def axis(H, K, left, right):
    P, R = (marked(H, K, row) for row in (left, right))
    marked_scales = {scale_at(H, K, r, s)[1] for r, s in (P, R)}
    data = []
    starts = set()
    for (x, y), (z, w) in ((P, R), (R, P)):
        for i, j in product((1, -1), repeat=2):
            kind, out = residual(H, K, (x, i*y), (z, j*w))
            entry = dict(tangent=str(x), signs=[i, j], kind=kind)
            if out is not None:
                r, s = out
                entry.update(r=str(r), ordinate=str(s))
                info = scale_at(H, K, r, s)
                if info is not None:
                    u, scale = info
                    entry.update(scale=str(scale), same_scale=scale in marked_scales)
                    t = cube_root(scale)
                    if t is not None:
                        x0 = u*t
                        assert (x0+t)**3-x0**3 == H and (x0+(1+r)*t)**3-x0**3 == K
                        entry["start"] = str(x0)
                        starts.add(x0**3)
            data.append(entry)
    return data, starts


def search(index):
    lo, hi, d, y, z = SYSTEMS[index]
    lo, hi = tuple(a*d for a in lo), tuple(a*d for a in hi)
    H, K = (lo[j]**3-lo[0]**3 for j in (1, 2))
    V, W = hi[0]**3-lo[0]**3, y**3-lo[1]**3
    R, C = (0, V, W), (0, H, K)
    rows, new_h = axis(H, K, lo, hi)
    cols, new_v = axis(V, W, (lo[1], hi[1], y), (lo[2], hi[2], z))
    h0, v0 = {lo[0]**3, hi[0]**3}, {lo[1]**3, lo[2]**3}
    left = {x-r for x in h0 | new_h for r in R if x > r}
    right = {x-c for x in v0 | new_v for c in C if x > c}
    joins = []
    for T in sorted(left & right):
        values = tuple(tuple(T+r+c for c in C) for r in R)
        grid = square(values)
        assert len(set(map(sum, (*grid, *zip(*grid))))) == 1
        roots = tuple(tuple(cube_root(v) for v in row) for row in values)
        count = sum(x is not None for line in roots for x in line)
        distinct = len(set(sum(values, ()))) == 9
        gen = any(T+r in new_h for r in R) or any(T+c in new_v for c in C)
        joins.append(dict(base=str(T), generated=gen, cubical_cells=count, distinct=distinct))
        if count == 9 and distinct:
            witness(square(roots))
    print(json.dumps(dict(system=index, rows=rows, cols=cols, joins=joins)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("system", type=int, choices=SYSTEMS)
    search(parser.parse_args().system)
