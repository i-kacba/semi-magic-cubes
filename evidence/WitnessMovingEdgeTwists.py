#!/usr/bin/env python3
"""Nested edge completion on the first unsearched twisted-cubic rectangle."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessFixedDiagonalGapRatio import MODULI, CUBES
from WitnessGapJoin import square
from WitnessRationalSupport import witness


ANCHOR = tuple(map(Q,(262745,857387,943363,1132285)))
WORDS = [(i,j) for i in range(-2,3) for j in range(-2,3) if i and j and abs(i)+abs(j)<=3]
CLOSED = {Q(9,11),Q(85,101),Q(35,79)}


def point(D,u,v):
    assert v**3-u**3==D
    return 12*D/(v-u),-36*D*(u+v)/(v-u)


def add(P,Q2):
    if P is None or Q2 is None:
        return P if Q2 is None else Q2
    x,y=P
    u,v=Q2
    if x==u and (y!=v or not y):
        return None
    m=3*x*x/(2*y) if x==u else (v-y)/(u-x)
    z=m*m-x-u
    return z,m*(x-z)-y


def multiple(P,n):
    if n<0:
        P,n=(P[0],-P[1]),-n
    R=None
    for _ in range(n):
        R=add(R,P)
    return R


def arm(p,q,w):
    D=p[1]**3-p[0]**3
    if not D:
        return None
    U=add(multiple(point(D,*p),w[0]),multiple(point(D,*q),w[1]))
    if U is None or not U[0]:
        return None
    X,Y=U
    u,v=(-Y-36*D)/(6*X),(36*D-Y)/(6*X)
    assert v**3-u**3==D
    return u,v


def diagonal_ratios(roots):
    ans = []
    for i,j in combinations(range(3),2):
        for k,l in combinations(range(3),2):
            a,b,c,d=(roots[m][n] for m,n in ((i,k),(i,l),(j,k),(j,l)))
            if any(x is None for x in (a,b,c,d)):
                continue
            u,v=sorted((abs(a-d),abs(b-c)))
            ans.append(u/v)
    return ans


def main():
    set_int_max_str_digits(0)
    a,b,d,e=ANCHOR
    assert a**3+e**3==b**3+d**3
    best=None
    stats=Counter()
    for row in WORDS:
        R=arm((a,b),(d,e),row)
        for pivot in (0,1):
            for col in WORDS:
                stats["charts"]+=1
                if R is None:
                    stats["row_pole"]+=1
                    continue
                g,h=R
                r,s,k,l=(a,b,d,e) if pivot==0 else (d,e,a,b)
                C=arm((r,g),(s,h),col)
                if C is None:
                    stats["column_pole"]+=1
                    continue
                v,w=C
                W=v**3+k**3-r**3
                roots=((r,s,v),(k,l,None),(g,h,w))
                present=[x for line in roots for x in line if x is not None]
                if min(*present,W)<=0:
                    stats["nonpositive"]+=1
                    continue
                if len(set(present))!=8 or W in {x**3 for x in present}:
                    stats["repeated"]+=1
                    continue
                stats["positive_eight"]+=1
                values=square(tuple(tuple(W if x is None else x**3 for x in line) for line in roots))
                sums={sum(line) for line in (*values,*zip(*values))}
                assert len(sums)==1
                z=cube_root(W)
                if z is not None:
                    witness(square(((r,s,v),(k,l,z),(g,h,w))))
                failed=next((x for x in MODULI if W.numerator%x not in CUBES[x] or
                             W.denominator%x not in CUBES[x]),None)
                score=MODULI.index(failed) if failed else len(MODULI)
                ratios=diagonal_ratios(roots)
                if not (set(ratios)&CLOSED) and (best is None or score>best[0]):
                    best=score,dict(row_word=row,pivot=pivot,column_word=col,
                                     roots=[[None if x is None else str(x) for x in y] for y in roots],
                                     ninth=str(W),common_sum=str(sums.pop()),failure=failed,
                                     old_group_ratios=list(map(str,ratios)))
    print(json.dumps(dict(anchor=[int(a) for a in ANCHOR],scope="nonzero mixed coefficients of l1 height at most 3",stats=stats)),flush=True)
    if best:
        print(json.dumps(dict(mode="control",prefix=best[0],**best[1])),flush=True)


if __name__=="__main__":
    main()

