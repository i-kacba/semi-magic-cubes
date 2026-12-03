#!/usr/bin/env python3
"""Find triples of distinct weighted representations relative to a fourth."""

import json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import cube_root, signature
from WitnessGapJoin import square
from WitnessRationalSupport import witness


def taxicab():
    marks = [(167,436),(228,423),(255,414)]
    return Q(1), Q(87539319), [tuple(map(Q,p)) for p in (*marks, *((b,a) for a,b in marks))]


def strip(first, second):
    (x,y,z), (a,b,c) = tuple(map(Q,first)), tuple(map(Q,second))
    H, L = y**3-x**3, z**3-y**3
    assert H > 0 and L > 0 and H == b**3-a**3 and L == c**3-b**3
    weight = H/L
    return weight, 1+weight, [(Q(1),Q(1)),(x/y,z/y),(a/b,c/b)]


def third(lam, p, q):
    a,b = p
    if p == q:
        d,e = -lam*b**2,a**2
        n = -3*(a*d**2 + lam*b*e**2)
    else:
        d,e = q[0]-a,q[1]-b
        n = 3*(a*a*d + lam*b*b*e)
    lead = d**3 + lam*e**3
    if lead:
        t = n/lead
        return a+t*d,b+t*e


def roster(lam, marks):
    initial = set(marks)
    first = initial | {r for p in marks for q in marks if (r:=third(lam,p,q)) is not None}
    second = first | {r for p in marks for q in first if (r:=third(lam,p,q)) is not None}
    return first, second


def as_cube_key(d):
    assert d > 0
    return signature(d.numerator * d.denominator**2)


def lifted(lam, total, fourth, triple, scales):
    u,v = fourth
    d = u**3 - triple[0][0]**3
    assert all(p[0]**3+lam*p[1]**3==total for p in (fourth,*triple))
    assert all(d == c**3*(u**3-a**3) and d/lam==c**3*(b**3-v**3)
               for (a,b),c in zip(triple,scales,strict=True))
    roots = tuple((a/u*c,c,b/v*c) for (a,b),c in zip(triple,scales,strict=True))
    present = [v for line in roots for v in line]
    if min(present)>0 and len(set(present))==9:
        witness(square(roots))


def scan(name, lam, total, marks):
    first, all_points = roster(lam, marks)
    assert all(a**3+lam*b**3==total for a,b in all_points)
    positive = sorted((a,b) for a,b in all_points if min(a,b)>0)
    pairs = local_max = exact_max = local_triples = 0
    for i, fourth in enumerate(positive):
        u,_ = fourth
        buckets = defaultdict(list)
        for p in positive[:i]:
            diff = u**3-p[0]**3
            buckets[as_cube_key(diff)].append((diff,p))
        for bucket in buckets.values():
            local_max = max(local_max,len(bucket))
            local_triples += len(bucket)*(len(bucket)-1)*(len(bucket)-2)//6
            classes = []
            for diff,point in bucket:
                for ref,points,scales in classes:
                    pairs += 1
                    root = cube_root(ref/diff)
                    if root is not None:
                        points.append(point)
                        scales.append(root)
                        if len(points)>=3:
                            for indices in combinations(range(len(points)),3):
                                ps = [points[i] for i in indices]
                                cs = [scales[i]/scales[indices[0]] for i in indices]
                                lifted(lam,total,fourth,ps,cs)
                        break
                else:
                    points,scales=[point],[Q(1)]
                    classes.append((diff,points,scales))
                exact_max = max(exact_max,len(points))
    print(json.dumps(dict(name=name, weight=str(lam), total=str(total), initial=len(marks),
                          first=len(first), final=len(all_points), positive=len(positive),
                          local_max=local_max, local_triples=local_triples,
                          exact_tests=pairs, exact_max=exact_max),sort_keys=True),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    scan("taxicab-3", *taxicab())
    scan("published-columns", *strip((51,72,115),(162,165,178)))
    scan("published-complete-rows", *strip((72,165,618),(115,178,619)))
    scan("published-secant-columns", *strip((72,115,675),(165,178,678)))
    scan("first-pencil-complete-rows",
         *strip((11,"765/16","35169/592"),("699/16","461/8","19631/296")))
