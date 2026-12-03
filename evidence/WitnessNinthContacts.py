#!/usr/bin/env python3
"""Cubic Hermite contacts on the genus-two quotients of the missing-root cover."""

from collections import Counter
from fractions import Fraction as Q
import json
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCommonProduct import sqrt
from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessRationalSupport import witness


def shift(x, a, b, c, d):
    return a-b*x+c*x*x-d*x**3, b-2*c*x+3*d*x*x, c-3*d*x, d


def at(poly, x):
    return sum(c*x**n for n,c in enumerate(poly))


def jet(D,E,p):
    x,y = p
    c = 4*E-2*D
    v = (6*x**5+3*c*x*x)/(2*y)
    w = (15*x**4+3*c*x-v*v)/(2*y)
    return v,w


def contacts(D,E,p,q):
    a,b = p
    c,d = q
    h = c-a
    v,w = jet(D,E,p)
    f,g = jet(D,E,q)
    z = (d-b-v*h)/h**2
    k = (f-v-2*z*h)/h**2
    yield '22', shift(a,b,v,z-h*k,k), (a,a,c,c)
    yield '31', shift(a,b,v,w,(d-b-v*h-w*h*h)/h**3), (a,a,a,c)
    yield '13', shift(c,d,f,g,(b-d+f*h-g*h*h)/(-h)**3), (a,c,c,c)
    for sign in (1,-1):
        m,n = (b-sign*D)/a**2,(d-sign*D)/c**2
        k = (n-m)/h
        yield '211', (sign*D,Q(0),m-k*a,k), (Q(0),Q(0),a,c)


def residual(D,E,C,roots):
    factor = [Q(1)]
    for r in roots:
        factor = [(factor[i-1] if i else 0)-(r*factor[i] if i<len(factor) else 0)
                  for i in range(len(factor)+1)]
    sextic = [D*D,0,0,4*E-2*D,0,0,1]
    delta = [v-sum(C[i]*C[n-i] for i in range(4) if 0<=n-i<4)
             for n,v in enumerate(sextic)]
    a = delta[6]
    b = delta[5]-a*factor[3]
    c = delta[4]-a*factor[2]-b*factor[3]
    R = (c,b,a)
    assert delta == [sum(R[i]*factor[n-i] for i in range(3) if 0<=n-i<5)
                     for n in range(7)]
    if not a:
        assert b or c
        return {(-c/b)} if b else set()
    d = sqrt(b*b-4*a*c)
    return {(d-b)/(2*a),(-d-b)/(2*a)} if d is not None else set()


def mark(row,D,axes):
    x,y,z = (row[i] for i in axes)
    u = x*y/z
    return u,2*x**3+D-u**3


def analyze(name,rows):
    A,B = rows
    stats = Counter(contacts=0, rational_residual_occurrences=0, fresh_points=0,
                    marked_branches=0, positive_new_starts=0, repeated_lift=0)
    for denom in range(3):
        a,b = (i for i in range(3) if i!=denom)
        axes = a,b,denom
        D,E = A[b]**3-A[a]**3,A[denom]**3-A[a]**3
        assert B[b]**3-B[a]**3 == D and B[denom]**3-B[a]**3 == E
        P,R = mark(A,D,axes),mark(B,D,axes)
        assert P[0]!=R[0] and P[0]*P[1]*R[0]*R[1] != 0
        marked = {P, (P[0], -P[1]), R, (R[0], -R[1])}
        stats['marked_branches'] += len(marked)
        old_starts = {A[a]**3, B[a]**3}
        fresh = set()
        for sign in (1,-1):
            for mode,C,known in contacts(D,E,P,(R[0],sign*R[1])):
                stats['contacts'] += 1
                roots = residual(D,E,C,known)
                stats['rational_residual_occurrences'] += len(roots)
                for x in roots-{0,P[0],R[0]}:
                    y = at(C,x)
                    fresh.update(((x,y),(x,-y)))
        stats['fresh_points'] += len(fresh)
        for x,y in sorted(fresh | marked):
            assert y*y == x**6+(4*E-2*D)*x**3+D*D
            T = (y+x**3-D)/2
            vals = T,T+D,T+E
            if x <= 0 or min(vals) <= 0 or T in old_starts:
                continue
            stats['positive_new_starts'] += 1
            r,s = (cube_root(t) for t in vals[:2])
            if r is not None and s is not None:
                z = r*s/x
                if z <= 0:
                    continue
                assert z**3 == vals[2]
                row = [None]*3
                for i,t in zip(axes,(r,s,z)):
                    row[i] = t
                if len(set(A+B+tuple(row))) == 9:
                    witness(square((A,B,tuple(row))))
                stats['repeated_lift'] += 1
    return dict(name=name,stats=stats)


def run():
    data = json.loads(Path('WitnessProjectiveShift.scan.jsonl').read_text())
    selected = {'sample','locally_admissible','6095719'}
    report = [analyze(d['name'],tuple(tuple(map(Q,d[key])) for key in ('first','second')))
              for d in data if d['name'] in selected]
    assert len(report) == len(selected) and {d['name'] for d in report} == selected
    print(json.dumps(report),flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    run()

