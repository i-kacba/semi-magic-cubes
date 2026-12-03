#!/usr/bin/env python3
"""Search the conics m = 1 + (r²-1)x² through the quotient-plane node."""

import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import gcd, isqrt

from cypari2 import Pari

pari = Pari()


def lift_square(r, x):
    delta = r*r - 1
    return r*r + delta*r*r*x*x + delta**3*x**4/3


def square_root(q):
    if q < 0:
        return None
    u, v = isqrt(q.numerator), isqrt(q.denominator)
    return Q(u, v) if u*u == q.numerator and v*v == q.denominator else None


def cube_root(q):
    n, d = q.numerator, q.denominator
    u = int(pari.sqrtnint(abs(n), 3)) * (-1 if n < 0 else 1)
    v = int(pari.sqrtnint(d, 3))
    return Q(u, v) if u**3 == n and v**3 == d else None


def geometry(r, x, y):
    lam = r*r - 1
    m = 1 + lam*x*x
    a, b = (m+x)/2, (m-x)/2
    c, d = (1+x*y)/2, (1-x*y)/2
    ell = lam*(m*m+m+1)
    scale = x*ell
    assert a**3 + b**3 == c**3 + d**3
    def section(t, v):
        slope_num = Q(3, 4)*(x*ell + 2*(m*m-v) + x*(m-v*v))
        return slope_num-scale*t, m*slope_num-scale*a
    u, u1 = section(c, y)
    v, v1 = section(d, -y)
    assert u1**3-u**3 == scale**3*(c**3-a**3)
    assert v1**3-v**3 == scale**3*(d**3-a**3)
    a, b, c, d = (scale*w for w in (a,b,c,d))
    for row_neg, col_neg in product((False, True), repeat=2):
        w, w1 = (-u1, -u) if row_neg else (u, u1)
        z, z1 = (-v1, -v) if col_neg else (v, v1)
        roots = tuple(w/scale for w in (a, c, z, d, b, z1, w, w1))
        if min(roots) <= 0 or len(set(roots)) != 8:
            continue
        corner = (w**3+z**3-a**3)/scale**3
        if corner <= 0:
            continue
        ninth = cube_root(corner)
        if ninth and ninth not in roots:
            grid = [roots[:3], roots[3:6], (roots[6], roots[7], ninth)]
            assert all(grid[i][j]**3 + grid[0][0]**3 == grid[i][0]**3 + grid[0][j]**3
                       for i in range(3) for j in range(3))
            print(json.dumps({'witness_additive_roots': [[str(k) for k in row] for row in grid],
                              'r': str(r), 'x': str(x), 'y': str(y)}), flush=True)
            raise SystemExit(80)
        yield dict(x=str(x), y=str(y), row_neg=row_neg, col_neg=col_neg,
                   roots=list(map(str, roots)), corner=str(corner))


def rational_box(height):
    return {Q(m, n) for n in range(1, height+1) for m in range(-height, height+1)
            if m and gcd(abs(m), n) == 1}


def elliptic_orbit(r, steps, seed=None):
    lam = r*r-1
    a, b = lam**3/3, lam*r*r
    aq, bq, rq = (pari(v.numerator)/v.denominator for v in (a,b,r))
    coeff = 4*rq*rq*aq
    E = pari.ellinit([0, bq, 0, -coeff, -bq*coeff])
    tors = pari.elltors(E)
    if seed is None:
        rank = pari.ellrank(E)
        generators = list(rank[3])
        rank_bounds = list(map(int, rank[:2]))
    else:
        x, y = seed
        assert y*y == lift_square(r, x)
        xq, yq = (pari(v.numerator)/v.denominator for v in (x, y))
        U = 2*rq*(yq+rq)/xq**2
        V = xq*(U**2-coeff)/(2*rq)
        generators = [pari([U, V])]
        assert pari.ellisoncurve(E, generators[0])
        rank_bounds = None
    points = []
    for ns in product(range(-steps, steps+1), repeat=len(generators)):
        P = pari([0])
        for G, n in zip(generators, ns):
            P = pari.elladd(E, P, pari.ellmul(E, G, n))
        for ts in product(*(range(int(order)) for order in tors[1])):
            U = P
            for T, j in zip(tors[2], ts):
                if j:
                    U = pari.elladd(E, U, pari.ellmul(E, T, j))
            if len(U) < 2 or U[0]**2 == coeff:
                continue
            x = Q(str(2*rq*U[1]/(U[0]**2-coeff)))
            if x:
                points.append(x)
    return set(points), rank_bounds, len(generators)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--r', type=Q, nargs='+')
    parser.add_argument('--height', type=int, default=20)
    parser.add_argument('--orbit', type=int, default=0)
    parser.add_argument('--seed', type=Q, nargs=2, metavar=('X', 'Y'))
    args = parser.parse_args()
    ratios = args.r or sorted(r for r in rational_box(5) if r > 0 and r not in (1, 2))
    if args.seed and (len(ratios) != 1 or not args.orbit):
        parser.error('--seed needs exactly one r and a nonzero orbit bound')
    for r in ratios:
        if r in (0, 1, 2, -1, -2):
            parser.error("r must define a smooth elliptic lift")
        box = rational_box(args.height)
        report = dict(r=str(r), height=args.height, box_size=len(box))
        orbit = set()
        if args.orbit:
            orbit, report['rank_bounds'], report['generators'] = elliptic_orbit(r, args.orbit, args.seed)
        hits, lifts = [], []
        for x in sorted(box | orbit, key=lambda x: (max(abs(x.numerator), x.denominator), x)):
            y = square_root(lift_square(r,x))
            if y is None:
                continue
            lifts.append(str(x))
            for v in {y,-y}:
                hits.extend(geometry(r,x,v))
        report.update(orbit_size=len(orbit), lifted_x=lifts, positive_forms=len(hits),
                      samples=hits[:2])
        print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
