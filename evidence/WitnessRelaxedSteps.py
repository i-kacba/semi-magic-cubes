#!/usr/bin/env python3
"""Join R55 endpoints on the conics obtained by releasing one ordinary step."""

import json
from fractions import Fraction as Q
from itertools import combinations
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import add, reflect, cube_root
from WitnessFixedStepTriples import SEEDS, flat, move, normalize, primitive, trials


WEIGHTS = (Q(1,2), Q(1,3))


def total(pair):
    return sum(pair)


def conic(first, second, i, j, weight):
    h, k = (first[m][1]-first[m][0] for m in (i,j))
    a, b = total(first[i]), total(first[j])
    u, v = total(second[i]), total(second[j])
    secant = (v-b)/(u-a)
    tangent = h*a/(k*b)
    m = secant + weight*(tangent-secant)
    lead = h-k*m*m
    if lead == 0:
        return None
    x = -2*(h*a-k*b*m)/lead
    A,B = a+x,b+m*x
    assert 3*(h*A*A-k*B*B)==k**3-h**3
    if A<=h or B<=k or (A,B) in ((a,b),(u,v)):
        return None
    return ((A-h)/2,(A+h)/2), ((B-k)/2,(B+k)/2)


def strips(first, second):
    left,right = map(tuple,(first,second))
    seen = {normalize(p) for p in (left,right)}
    for i,j in combinations(range(3),2):
        for endpoint,(a,b) in enumerate(((left,right),(right,left))):
            for weight in WEIGHTS:
                pairs = conic(a,b,i,j,weight)
                out = []
                if pairs is None:
                    yield i,j,endpoint,weight,False,out
                    continue
                p,q = (tuple(reversed(pair)) for pair in pairs)
                D = p[0]**3-p[1]**3
                assert D>0 and q[0]**3-q[1]**3 == D
                for r in (q,reflect(q)):
                    candidate = add(p,r)
                    if candidate is None:
                        continue
                    for y,x in (candidate,reflect(candidate)):
                        assert y**3-x**3 == D
                        row = tuple(sorted((*pairs,(x,y))))
                        if x<=0 or len(set(flat(row)))!=6:
                            continue
                        key = normalize(row)
                        if key not in seen:
                            out.append(row)
                            seen.add(key)
                yield i,j,endpoint,weight,True,out


def main():
    left,right = (row for _,row in move(SEEDS[3056473]))
    d,e = (row[0][1]**3-row[0][0]**3 for row in (left,right))
    assert cube_root(d/e) is None
    h,k = (left[i][1]-left[i][0] for i in (0,1))
    a,b = (total(left[i]) for i in (0,1))
    u,v = (total(right[i]) for i in (0,1))
    cross = 6*(h*a*u-k*b*v)+2*(h**3-k**3)
    assert cross!=0
    best = None
    for i,j,endpoint,weight,positive,rows in strips(left,right):
        eight = 0
        chords = 0
        for row in rows:
            attempts,probes = trials(row)
            eight += len(probes)
            chords += attempts
            for k,l,w,z,ninth,value in sorted(probes):
                roots = primitive(flat(row)+(w,z))
                size = max(roots)
                if best is None or size<best[0]:
                    best = size, dict(kept_steps=[i,j],endpoint=endpoint,weight=str(weight),
                                      positions=[k,l],rows=[[str(x) for x in p] for p in row],
                                      lower=str(w),upper=str(z),forced=str(ninth),sum=str(value),
                                      primitive_roots=roots)
        print(json.dumps(dict(kept=[i,j],endpoint=endpoint,weight=str(weight),positive=positive,
                              strips=len(rows),chords=chords,eight=eight)),flush=True)
    print(json.dumps(dict(example=None if best is None else best[1])),flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    main()
