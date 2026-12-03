#!/usr/bin/env python3
"""Move three equal-difference pairs with their ordinary steps held fixed."""

import json
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm, prod

from WitnessCommonProduct import sqrt
from WitnessCubeClassJoin import add, reflect, cube_root
from WitnessGapJoin import square
from WitnessRationalSupport import witness


SEEDS = {
    3056473: ((119, 168), (222, 241), (378, 385)),
    3442887: ((4, 151), (41, 152), (617, 620)),
    3492125: ((27, 152), (100, 165), (480, 485)),
}


def elliptic_add(a, b, p, q):
    x, y = p
    z, w = q
    if x == z:
        if y != w or not y:
            return None
        slope = (3*x*x - 2*(a+b)*x + a*b)/(2*y)
    else:
        slope = (w-y)/(z-x)
    u = slope*slope + a+b-x-z
    v = slope*(x-u)-y
    assert v*v == u*(u-a)*(u-b)
    return u, v


def move(rows):
    steps = [y-x for x,y in rows]
    h0,h1,h2 = steps
    k = prod(steps)
    a,b = (Q(k*(h**3-h0**3),3) for h in (h1,h2))
    t = [x+y for x,y in rows]
    p = Q(k*h0*t[0]**2), Q(k*k*prod(t))
    assert p[1]**2 == p[0]*(p[0]-a)*(p[0]-b)
    double = elliptic_add(a,b,p,p)
    triple = elliptic_add(a,b,p,double)
    fifth = elliptic_add(a,b,double,triple)
    for n, (x, _) in ((3,triple),(5,fifth)):
        sums = [sqrt((x-shift)/(k*h)) for shift,h in zip((0,a,b),steps)]
        assert all(t is not None for t in sums)
        if not all(t > h for t,h in zip(sums,steps)):
            yield n, None
            continue
        pairs = tuple(((t-h)/2,(t+h)/2) for t,h in zip(sums,steps))
        assert [y-x for x,y in pairs] == steps
        assert len({y**3-x**3 for x,y in pairs}) == 1
        assert pairs == tuple(sorted(pairs))
        yield n, pairs


def flat(rows):
    return tuple(value for row in rows for value in row)


def normalize(rows):
    roots = flat(rows)
    return tuple(Q(r)/roots[0] for r in roots)


def primitive(roots):
    scale = lcm(*(r.denominator for r in roots))
    scaled = tuple(int(r*scale) for r in roots)
    g = gcd(*scaled)
    return tuple(x//g for x in scaled)


def trials(rows):
    used = flat(rows)
    fresh = set()
    attempts = 0
    for i,j in combinations(range(3),2):
        k = 3-i-j
        p = rows[j][0], rows[i][0]
        q = rows[j][1], rows[i][1]
        D = p[0]**3-p[1]**3
        assert D == q[0]**3-q[1]**3
        for right in (q,reflect(q)):
            attempts += 1
            r = add(p,right)
            if r is None:
                continue
            for z,w in (r,reflect(r)):
                assert z**3-w**3 == D
                shift = w**3-p[1]**3
                nine = rows[k][0]**3+shift
                if shift in (0, rows[i][1]**3-rows[i][0]**3):
                    continue
                if min(z,w,nine)<=0 or len(set(used+(w,z)))!=8 or nine in {v**3 for v in used+(w,z)}:
                    continue
                column = {i:w**3,j:z**3,k:nine}
                grid = square(tuple((a**3,b**3,column[m]) for m,(a,b) in enumerate(rows)))
                totals = {sum(line) for line in grid+tuple(zip(*grid))}
                assert len(totals)==1
                root = cube_root(nine)
                if root is not None:
                    column[k] = root
                    column[i],column[j] = w,z
                    witness(square(tuple((a,b,column[m]) for m,(a,b) in enumerate(rows))))
                fresh.add((i,j,w,z,nine,next(iter(totals))))
    return attempts,fresh


def main():
    seen = {normalize(rows) for rows in SEEDS.values()}
    best = None
    for D,seed in SEEDS.items():
        assert all(y**3-x**3==D for x,y in seed)
        for n,rows in move(seed):
            report = dict(gap=D, multiple=n, positive=rows is not None)
            if rows is not None:
                key = normalize(rows)
                assert key not in seen and len(set(flat(rows)))==6
                seen.add(key)
                new_gap = rows[0][1]**3-rows[0][0]**3
                attempts,probes = trials(rows)
                report.update(new_gap=str(new_gap), chords=attempts, eight=len(probes),
                              original_cube_class=cube_root(new_gap/D) is not None)
                for i,j,w,z,ninth,total in sorted(probes):
                    roots = primitive(flat(rows)+(w,z))
                    example = dict(gap=D,multiple=n,positions=[i,j],rows=[[str(x) for x in p] for p in rows],
                                   lower=str(w),upper=str(z),forced=str(ninth),sum=str(total),
                                   primitive_roots=roots)
                    size = min(roots)
                    if best is None or size>best[0]:
                        best = size,example
            print(json.dumps(report),flush=True)
    print(json.dumps(dict(example=None if best is None else best[1])),flush=True)


if __name__ == '__main__':
    main()
