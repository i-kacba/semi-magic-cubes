#!/usr/bin/env python3
"""Find different factorizations via the two elliptic quotients of a product level."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessMovedArm import from_control
from WitnessRationalSupport import witness


def sqrt(n):
    if n < 0:
        return None
    r, s = isqrt(n.numerator), isqrt(n.denominator)
    if r*r == n.numerator and s*s == n.denominator:
        return Q(r, s)


def complement(r):
    return 1-r**3


def known_levels():
    yield '97', ((Q(1,2),Q(3,131)),(Q(59,131),Q(1,3)))
    yield 'local', ((Q(2,15),Q(14329251,384234031)),(Q(389010439,3458106279),Q(1,10)))
    yield 'perimeter', ((Q(389010439,3458106279),Q(1002994001,9940030010)),)

    r50 = json.loads(Path('WitnessDoubleArm.scan.jsonl').read_text())['sample']
    a, b, _ = from_control(r50)
    bad = json.loads(Path('WitnessMovedArm.scan.jsonl').read_text())['sample']
    y, x = map(Q, bad['point'])
    assert bad['ordered'] == [0,2,1] and not bad['transpose']
    yield 'R51', ((a[0]*b[1]/(b[0]*a[1]),a[0]*y/(x*a[2])),)


def add(p, q, A):
    if p is None or q is None:
        return q if p is None else p
    x,y = p
    u,v = q
    if x == u and y+v == 0:
        return None
    slope = (3*x*x+A)/(2*y) if p == q else (v-y)/(u-x)
    z = slope*slope-x-u
    return z,slope*(x-z)-y


def neg(p):
    return None if p is None else (p[0],-p[1])


def quotient(Q0, r, s, e):
    """e=1 uses X+1; e=-1 uses X-1."""
    alpha = 4*(Q0-1) if e == 1 else 4*Q0
    X = r/s
    Y = 1+X**3-2*r**3
    if X+e == 0:
        return None
    z = X+1/X+2*e
    v = Y*(X+e)/X**2
    return 3+alpha/z, alpha*v/z**2


def orbit(Q0, marks, e):
    alpha = 4*(Q0-1) if e == 1 else 4*Q0
    A, B = -6*e*alpha-27, alpha**2+18*e*alpha+54
    T = (Q(3),alpha)
    assert add(T,T,A) == neg(T)
    points = [quotient(Q0,r,s,e) for r,s in marks]
    assert all(p is None or p[1]**2 == p[0]**3+A*p[0]+B for p in points)
    candidates = {q for p in points for q in (p,add(p,p,A),add(add(p,p,A),p,A))}
    for p,q in combinations(points,2):
        for v in (q,neg(q)):
            candidates.add(add(p,v,A))
            candidates.add(add(add(p,p,A),v,A))
            candidates.add(add(p,add(v,v,A),A))
    all_points = {add(p,t,A) for p in candidates for t in (None,T,neg(T))}
    Xs = set()
    for p in all_points:
        if p is None or p[0] == 3:
            continue
        u = alpha/(p[0]-3)-2*e
        if u < 2:
            continue
        d = sqrt(u*u-4)
        if d is not None:
            Xs.add((u-d)/2)
    return Xs, len(all_points)


def decode(Q0, X):
    Z = X**3
    y = sqrt(Z*Z+(4*Q0-2)*Z+1)
    if y is None:
        return []
    out = set()
    for d in (y,-y):
        s3 = (1+Z-d)/(2*Z)
        r3 = Z*s3
        if 0<r3<1 and 0<s3<1:
            r,s = cube_root(r3),cube_root(s3)
            if r is not None and s is not None:
                assert complement(r)*complement(s) == Q0
                out.add(tuple(sorted((r,s))))
    return sorted(out)


def fibre(A, B, stats):
    a,d = sorted(map(complement,A))
    b,c = sorted(map(complement,B))
    if b < a:
        a,b,c,d = b,a,d,c
    assert 0<a<b<=c<d<1 and a*d == b*c
    k = c/a
    edge = cube_root(1-d)
    shapes = set()
    for q in (Q(1,4),Q(1,2),Q(3,4)):
        s = 1-(q*edge)**3
        shapes.update((s/k,b/s))
    best = None
    for t in sorted(shapes):
        vals = (1-t,1-k*t,1-a/t,1-b/t)
        assert min(vals) > 0
        rs = [cube_root(w) for w in vals]
        stats['physical_trials'] += 1
        lifted = sum(r is not None for r in rs)
        stats[str(lifted)+'_axial_cubes'] += 1
        if lifted == 4:
            g = ((Q(1),1/rs[2],1/rs[3]),(1/rs[0],None,None),(1/rs[1],None,None))
            roots = tuple(tuple(cube_root(g[i][0]**3+g[0][j]**3-1) for j in range(3)) for i in range(3))
            assert all(r is not None for row in roots for r in row)
            if len(set(sum(roots,()))) == 9:
                witness(square(roots))
        candidate = (lifted,t,vals)
        if best is None or candidate[0] > best[0]:
            best = candidate
    return dict(shape=list(map(str,(a,b,c,d))), best=dict(count=best[0],t=str(best[1]),
                radicands=list(map(str,best[2]))))


def run():
    data = []
    for name, raw in known_levels():
        marks = sorted({tuple(sorted(pair)) for pair in raw})
        Q0 = complement(marks[0][0])*complement(marks[0][1])
        assert all(complement(r)*complement(s) == Q0 for r,s in marks)
        ratios = {Q(1)}
        sizes = []
        for e in (1,-1):
            xs,size = orbit(Q0,marks,e)
            ratios.update(xs)
            sizes.append(size)
        assert {r/s for r,s in marks} <= ratios
        found = sorted({pair for x in ratios for pair in decode(Q0,x)})
        new = [pair for pair in found if pair not in marks]
        stats = Counter()
        shapes = [fibre(a,b,stats) for a,b in combinations(found,2)]
        data.append(dict(name=name,Q=str(Q0),marks=[list(map(str,p)) for p in marks],
                         quotient_points=sizes,ratios=len(ratios),new=[list(map(str,p)) for p in new],
                         factorizations=len(found),stats=stats,shapes=shapes))
    print(json.dumps(data),flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    run()

