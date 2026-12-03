#!/usr/bin/env python3
"""Join two norm-gated doubles at the common root of adjacent bands."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm
from pathlib import Path
from sys import argv, set_int_max_str_digits

from cypari2 import Pari
from WitnessBandCosets import division, local_add, red
from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import arm, multiple, point
from WitnessMovingHalfBands import decode
from WitnessRationalSupport import witness

WORDS = ((1,1),(1,-1),(-1,1),(2,0),(0,2),(2,-1),(-1,2),(2,1),(1,2))
TAILS = (6,7,8)
PLACES = (5,7,11,13,17,19,23,29,31,37,43)


def conic(c,t):
    if c == 1:
        if t*t == 1:
            return None
        r = (2*t-t*t)/(1-t*t)
        z = 1+t*(r-1)
    else:
        r = (6*t*t-6*t+1)/(3*t*t-1)
        z = 1+t*(r-2)
    assert r*r-r+1 == c*z*z
    return r,z


def half_labels(bound):
    out=[]
    for c,n in product((1,3),range(1,bound+1)):
        for m in range(1,n+1):
            if gcd(m,n)!=1:
                continue
            h=conic(c,Q(m,n))
            if h is not None and 1<h[0] and h[0]**3<2:
                out.append(((c,m,n),h[0]))
    assert len({r for _,r in out})==len(out)
    return out


def doubling_ratio(r):
    return (2*r**3-1)/(r*(2-r**3))


def split_part(r):
    a,b = r.denominator,r.numerator
    norm = a*a-a*b+b*b
    return norm//3 if norm%3==0 else norm


def split_check(r):
    B = split_part(r)
    remaining = B
    for p in range(2,isqrt(B)+1):
        while remaining%p==0:
            assert p%3==1
            remaining//=p
    assert remaining==1 or remaining%3==1
    q=doubling_ratio(r)
    x,y=q.denominator,q.numerator
    assert B>1 and (x*x+x*y+y*y)%B**3==0
    return B


def strips(labels):
    for (label,r),k in product(labels,TAILS):
        D=r**3-1
        H=point(D,Q(1),r)
        p0=decode(D,multiple(H,2))
        tail=decode(D,multiple(H,-k))
        assert p0[1]/p0[0]==doubling_ratio(r)
        if tail is None or not 0<p0[0]<1<tail[0]:
            continue
        if len({*p0,Q(1),r,*tail})!=6:
            continue
        yield label,k,(p0,(Q(1),r),tail)


def readout(s):
    return [[str(r) if r is not None else None for r in p] for p in s]


def first_cubes(s,z):
    a,d,u=(p[0] for p in s)
    return z**3+d**3-a**3,z**3+u**3-a**3


def admissible(grid,corner):
    present=[r for row in grid for r in row if r is not None]
    return min(*present,corner)>0 and len(set(present))==8 and corner not in {r**3 for r in present}


def exact_totals(grid,corner):
    mat=square(tuple(tuple(corner if r is None else r**3 for r in row) for row in grid))
    total, = {sum(row) for row in (*mat,*zip(*mat))}
    return total


def outside_halves(b,z):
    D=z**3-b**3
    P=point(D,b,z)
    for p in PLACES:
        if D.denominator%p==0 or D.numerator%p==0 or (s:=red(P,p)) is None:
            continue
        E=-432*(D.numerator*pow(D.denominator,-1,p))**2%p
        affine=[(x,y) for x,y in product(range(p),repeat=2) if (y*y-x**3-E)%p==0]
        if all(local_add(U,U,p) != s for U in affine):
            return dict(prime=p,point=s,coefficient=E,affine=len(affine),gap=str(D))
    return None


def rational_halves(b,z,pari):
    D=z**3-b**3
    return tuple(filter(None,(decode(D,F) for F in division(D,point(D,b,z),2,pari))))


def norm_squareclass(pair):
    a,b=pair
    s=a*a-a*b+b*b
    return [c for c in (1,3) if (t:=s/c)>0 and
            isqrt(t.numerator)**2==t.numerator and isqrt(t.denominator)**2==t.denominator]


def support(rows):
    a = sorted(Q(r) for row in rows for r in row if r)
    return tuple(r/a[0] for r in a)


def archive_membership(control):
    key = support(control)
    primitive = Path("../jobs/axial-secant-archive-audit/primitive-grids.jsonl")
    saved = any(support([json.loads(s)["roots"]])==key for s in primitive.read_text().splitlines())
    return dict(primitive_fixed_sum=saved)


def main(bound):
    labels=half_labels(bound)
    parts={label:split_check(r) for label,r in labels}
    frames=tuple(strips(labels))
    counts=Counter()
    for (label,k,s),(label2,r2) in product(frames,labels):
        counts["two_double_labels"]+=1
        a,b=s[0]
        z=b*doubling_ratio(r2)
        clear=lcm(a.denominator,b.denominator,z.denominator)
        A,B,C=(int(clear*x) for x in (a,b,z))
        shared=gcd(parts[label],parts[label2])
        assert ((C-A)*(A+B+C))%shared**3==0
        counts["shared_split"]+=shared>1
        u,v=first_cubes(s,z)
        x=cube_root(u)
        y=cube_root(v)
        counts["first_extra_cube"]+=x is not None
        counts["second_extra_cube"]+=y is not None
        if x is not None and y is not None:
            g=(s[0]+(z,),s[1]+(x,),s[2]+(y,))
            roots=[r for row in g for r in row]
            if min(roots)>0 and len(set(roots))==9:
                witness(square(g))
            counts["degenerate"]+=1
    pari=Pari()
    best=None
    for (label,k,s),word in product(frames,WORDS):
        a,b=s[0]
        d,e=s[1]
        counts["transverse_labels"]+=1
        P=arm((a,d),(b,e),word)
        if P is None or not b<P[0]:
            continue
        z,w=P
        middle,corner=first_cubes(s,z)
        assert w**3==middle
        grid=(s[0]+(z,),s[1]+(w,),s[2]+(None,))
        if not admissible(grid,corner):
            continue
        counts["transverse_eligible"]+=1
        total=exact_totals(grid,corner)
        r=cube_root(corner)
        if r is not None:
            witness(square((grid[0],grid[1],s[2]+(r,))))
        fail=outside_halves(b,z)
        if fail is None:
            halves=rational_halves(b,z,pari)
            counts["quartic_tests"]+=1
            counts["any_second_half"]+=bool(halves)
            counts["second_half_with_norm"]+=any(norm_squareclass(p) for p in halves)
            continue
        counts["local_no_second_half"]+=1
        size=max(x.numerator.bit_length()+x.denominator.bit_length() for row in grid for x in row if x)
        if best is None or size<best[0]:
            best=(size,dict(half=label,split_part=parts[label],tail=-k,word=word,rows=readout(grid),
                            corner=str(corner),sum=str(total),reduction=fail))
    control = best[1] if best else None
    if control:
        control["archive"] = archive_membership(control["rows"])
    print(json.dumps(dict(bound=bound,halves=len(labels),classes=Counter(c for (c,m,n),_ in labels),
                          frames=len(frames),counts=counts,control=control)),flush=True)
    for label,k,s in frames:
        print(json.dumps(dict(half=label,tail=-k,strip=readout(s))),flush=True)


if __name__=="__main__":
    set_int_max_str_digits(0)
    main(int(argv[1]))
