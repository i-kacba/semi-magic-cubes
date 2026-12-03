"""Test the cell-packet reduction rules independently on the 400 exact pairs."""
from collections import Counter
import csv
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
def scale(D,field_disc):
    sf=field_disc//4 if field_disc%4==0 else field_disc
    n=isqrt(D//sf)
    assert sf*n*n==D
    v=1;p=2
    while p**3<=n:
        while n%p**3==0:
            n//=p**3;v*=p
        p+=1
    return v
def mod(x,p):
    return x.numerator*pow(x.denominator,-1,p)%p
def mark(a):
    s=[v**3 for v in a]
    return [(4*a[(i+1)%3]*a[(i+2)%3],4*(2*s[i]-sum(s))) for i in range(3)]
def red(P,p):
    x,y=P
    return None if x.denominator%p==0 else (mod(x,p),mod(y,p))
from functools import lru_cache
from itertools import combinations_with_replacement
@lru_cache(None)
def all_regular(p,d):
    S=set()
    for a,b,c in combinations_with_replacement(range(p),3):
        if ((a**3-b**3-c**3)**2-4*(b*c)**3-d)%p:continue
        S.add(tuple(sorted((x%p,y%p) for x,y in mark((a,b,c)))))
    return S
def check(rows):
    counts=Counter();valid=[5,7,11,13,19,23,37,43,73,373,463]
    for v,w in zip(rows,rows,strict=True):
        assert v['grid']==w['grid']
        D=int(v['D']);v0=scale(D,int(v['d']));d=D//v0**6
        a,b=[[F(int(row[k]),v0) for k in ('a','b','c')] for row in (v,w)]
        m,n=mark(a),mark(b)
        common,=[i for i in range(3) if v['permutation'][i]==w['permutation'][i]]
        assert m[common]==n[common] and sorted(a)!=sorted(b)
        for p in valid:
            if 6*d%p==0:continue
            for line,P in [(a,m),(b,n)]:
                Q=[red(t,p) for t in P];num=Q.count(None)
                assert num!=2
                if num==0:
                    l=[mod(x,p) for x in line]
                    assert [tuple(y%p for y in pt) for pt in mark(l)]==Q
                    if p<=19:
                        assert tuple(sorted(Q)) in all_regular(p,d%p)
                        counts['independent exhaustive support']+=1
                elif num==1:
                    (x1,y1),(x2,y2)=[t for t in Q if t is not None]
                    assert (y1+y2)%p==0 and (x1**3-x2**3)%p==0
                else:
                    # An independent Q_p factorization of the original line is checked in controls.gp.
                    counts['triple-pole line-prime']+=1
                counts[('regular','one pole','unused','all poles')[num]]+=1
            assert red(m[common],p)==red(n[common],p)
            counts['common projections']+=1
        counts['pairs']+=1
    print(dict(counts));assert counts['pairs']==400
with (Path(__file__).parent.parent/'lines/control_results.csv').open() as f:check(iter(csv.DictReader(f)))
