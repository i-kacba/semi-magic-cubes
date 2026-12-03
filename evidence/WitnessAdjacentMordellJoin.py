#!/usr/bin/env python3
"""Intersect independent adjacent-gap Mordell words at a projective middle root."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessDriftMordellSearch import diamond, local_add, local_point, steps
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import add, multiple, point
from WitnessRationalSupport import witness


BOUND = 12


def good_primes(H, J, left, right):
    for p in range(5, 252, 2):
        if H%p and J%p and all((z-a)%p for a,z in (*left,*right)):
            if all(p%d for d in range(2,isqrt(p)+1)):
                yield p


def local_keys(D, pairs, words, p, left):
    A,B = (steps(local_point(D,(a,0,b),p),BOUND,p) for a,b in pairs)
    root_sign = 1 if left else -1
    result = {}
    for w in words:
        R = local_add(A[w[0]],B[w[1]],p)
        if R is None or R[0]==0:
            result[w] = p
        else:
            x,y = R
            result[w] = (root_sign*36*D-y)*pow(6*x%p,-1,p)%p
    return result


def signed_points(D, pairs):
    return [point(Q(D),*map(Q,pair)) for pair in pairs]


def decode(D, marks, w):
    S = add(multiple(marks[0],w[0]),multiple(marks[1],w[1]))
    if S is None or not S[0]:
        return None
    x,y = S
    a,b = (-y-36*D)/(6*x),(36*D-y)/(6*x)
    assert b**3-a**3==D
    return a,b


def counts(L, R):
    lc, rc = Counter(L.values()), Counter(R.values())
    return sum(c*rc[k] for k,c in lc.items())


def good_test(rows, H, J, left, right, hits):
    selected = 0
    for w,v in hits:
        a,b = left[w] or (None,None)
        y,z = right[v] or (None,None)
        if b is None or y is None or b!=y:
            continue
        selected += 1
        candidate = a,b,z
        assert b**3-a**3 == H and z**3-b**3 == J
        roots = (*rows,candidate)
        if min(x for r in roots for x in r)>0 and len({x for r in roots for x in r})==9:
            witness(square(roots))
    return selected


def mismatch_control(rows, H, J, L, R, left, right, primes):
    old = set(x for row in rows for x in row)
    eligible = []
    for w,v in product(left, right):
        a,b = left[w] or (None,None)
        u,z = right[v] or (None,None)
        if a is None or u is None or min(a,b,u,z)<=0:
            continue
        if len({a,b,u,z}) != 4 or old.intersection((a,b,u,z)):
            continue
        prefix = next((i for i,(l,r) in enumerate(zip(L[w],R[v],strict=True)) if l!=r),len(primes))
        if prefix == len(primes):
            continue
        eligible.append((-prefix, sum(map(abs,(*w,*v))),w,v))
    if not eligible:
        return None
    minus,_,w,v = min(eligible)
    a,b=left[w]
    u,z=right[v]
    prefix=-minus
    p=primes[prefix][0]
    return dict(words=[w,v],left=list(map(str,(a,b))),right=list(map(str,(u,z))),
                shared_prefix=prefix, first_difference=[p,L[w][prefix],R[v][prefix]])


def scan(rows):
    H = rows[0][1]**3-rows[0][0]**3
    J = rows[0][2]**3-rows[0][1]**3
    left = [r[:2] for r in rows]
    right = [r[1:] for r in rows]
    assert H>0 and J>0 and all(b**3-a**3==H for a,b in left) and all(b**3-a**3==J for a,b in right)
    words = diamond(BOUND)
    L,R = ({w:() for w in words} for _ in range(2))
    places=[]
    before=len(words)**2
    for p in good_primes(H,J,left,right):
        A,B = local_keys(H,left,words,p,True),local_keys(J,right,words,p,False)
        lc,rc = ({w:(*side[w],new[w]) for w in words} for side,new in ((L,A),(R,B)))
        now = counts(lc,rc)
        if now<before:
            L,R=lc,rc
            places.append([p,before,now])
            before=now
    groups=defaultdict(list)
    for w,value in L.items():
        groups[value].append(w)
    matches=[(w,v) for v,key in R.items() for w in groups[key]]
    P,Q2=signed_points(H,left),signed_points(J,right)
    trial=diamond(3)
    left_exact={w:decode(H,P,w) for w in set(trial)|{w for w,_ in matches}}
    right_exact={v:decode(J,Q2,v) for v in set(trial)|{v for _,v in matches}}
    exact=good_test(rows,H,J,left_exact,right_exact,matches)
    ctrl=mismatch_control(rows,H,J,L,R,{w:left_exact[w] for w in trial},
                          {w:right_exact[w] for w in trial},places)
    return dict(bound=BOUND,words_per_side=len(words),places=places,matched=matches,exact_affine=exact,
                control=ctrl)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    records = [r for s in Path(argv[1]).read_text().splitlines() if 'integral' in (r:=json.loads(s))]
    assert len(records)==4
    for i,r in enumerate(records):
        print(json.dumps(dict(band=i,**scan(r['integral'])),sort_keys=True),flush=True)
