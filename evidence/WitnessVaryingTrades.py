#!/usr/bin/env python3
"""Vary both diagonal pairs, then search trades on the resulting sum rosters."""

import json
from itertools import chain, combinations_with_replacement, product
from math import gcd, lcm
from sys import set_int_max_str_digits

from WitnessFermatCycle import Q, cube_root
from WitnessRationalSupport import find_trade, full_lines, four_cycles, peeled_roster, witness

# Row-major roots in [[?,u,v],[w,e,f],[z,h,i]], omitting the corner.
SEEDS = {
    "fresh": (16904, 34596, 24273, 1001970, 17463, 31727, 24550, 1001961),
    "p193": (94581, 848160, 277140, 3889260, 5300, 838581, 273419, 3876240),
    "r12": (74655, 1341025, 420280, 5143137, 43575, 1327200, 419650, 5113512),
}


def third(P, R, sign):
    x, y = P
    u, v = R
    if P == R:
        a, b = sign*y*y, x*x
        top = -3*(x*a*a - sign*y*b*b)
    else:
        a, b = u-x, v-y
        top = 3*(x*x*a - sign*y*y*b)
    lead = a**3 - sign*b**3
    if lead == 0:
        return None
    s = top/lead
    return x+s*a, y+s*b


def diagonal_pairs(P):
    points = {P, (-P[1], -P[0])}
    for _ in range(2):
        more = {third(U,V,1) for U,V in combinations_with_replacement(sorted(points),2)}
        points |= more - {None}
    assert all(r**3-h**3 == P[0]**3-P[1]**3 for r,h in points)
    return points


def enrich(grid, total):
    _, u, v, w, e, f, z, h, i = chain.from_iterable(grid)
    extra = set()
    for pivot, P, R in ((e,(w,f),(u,h)),(f,(w,e),(v,i)),
                        (h,(z,i),(u,e)),(i,(z,h),(v,f))):
        p2, r2 = third(P,P,-1), third(R,R,-1)
        chords = [(P,R)]
        if r2 is not None:
            chords.append((P,r2))
        if p2 is not None:
            chords.append((R,p2))
        for lhs,rhs in chords:
            for other in (rhs,rhs[::-1]):
                out = third(lhs,other,-1)
                if out is None or min(out) <= 0 or len({pivot,*out}) < 3:
                    continue
                edge = tuple(sorted((pivot,*out)))
                assert sum(x**3 for x in edge) == total
                extra.add(edge)
    return extra


def primitive_control(grid, total, corner):
    roots = tuple(x for x in chain.from_iterable(grid) if x is not None)
    d = lcm(*(x.denominator for x in roots))
    ns = [int(x*d) for x in roots]
    divisor = gcd(*ns)
    scale = Q(d,divisor)
    assert (total*scale**3).denominator == 1 and (corner*scale**3).denominator == 1
    out = [x//divisor for x in ns]
    assert gcd(*out) == 1
    fixed = (roots[0],roots[1],roots[2],roots[5])
    fixed_gcd = gcd(*(int(x) for x in fixed))
    return dict(roots=list(map(str,roots)), primitive_roots=out, common_root_denominator=d,
                denominator_at_primitive_marks=lcm(*(x.denominator for x in
                                                      (q/fixed_gcd for q in roots))),
                sum=str(total), corner=str(corner))


def run(name, seed):
    u,v,w,e,f,z,h,i = map(Q,seed)
    assert u**3+v**3 == w**3+z**3
    seed_pairs = ((e,i),(f,h))
    groups = [diagonal_pairs(P) for P in seed_pairs]
    assert e**3-i**3 == v**3-w**3 and f**3-h**3 == u**3-w**3
    rosters = {}
    controls = []
    grids = []
    for P,R in product(*map(sorted,groups)):
        e1,i1 = P
        f1,h1 = R
        roots = (u,v,w,e1,f1,z,h1,i1)
        if min(roots) <= 0 or len(set(roots)) != 8:
            continue
        grid = ((None,u,v),(w,e1,f1),(z,h1,i1))
        total = w**3+e1**3+f1**3
        corner = total-u**3-v**3
        if corner <= 0:
            continue
        values = ((corner,u**3,v**3),(w**3,e1**3,f1**3),(z**3,h1**3,i1**3))
        assert all(sum(L) == total for L in (*values,*zip(*values)))
        root = cube_root(corner)
        if root is not None and root not in roots:
            witness(((root,u,v),grid[1],grid[2]))
        changed = (P,R) != seed_pairs
        bases = full_lines(grid)
        edges = bases | enrich(grid,total)
        rosters.setdefault(total,set()).update(edges)
        grids.append((total,grid,edges-bases))
        if changed and root is None:
            controls.append(primitive_control(grid,total,corner))
    new_cycles = []
    all_peel = True
    for total, edges in rosters.items():
        removed, core = peeled_roster(edges)
        all_peel &= not core
        find_trade(core)
        _, found = four_cycles(total,edges)
        old = {frozenset(map(str, (v for v in chain.from_iterable(grid) if v is not None)))
               for s,grid,_ in grids if s == total}
        new_cycles.extend(x for x in found if frozenset(x["roots"]) not in old)
    simple = all(sum(sum(x in F for F in rosters[s] if F != E) > 0 for x in E) <= 1
                 for s,_,extra in grids for E in extra)
    chosen = min((c for c in controls if c["denominator_at_primitive_marks"] != 1),
                 key=lambda c: max(c["primitive_roots"]),default=None)
    print(json.dumps(dict(seed=name, diagonal_counts=list(map(len,groups)), candidates=len(grids),
                          sums=len(rosters), triples=sum(map(len,rosters.values())),
                          all_peel=all_peel, extra_lines_one_contact=simple,
                          new_cycles=new_cycles, new_direct_eight=len(controls), control=chosen)),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    for name, seed in SEEDS.items():
        run(name,seed)
