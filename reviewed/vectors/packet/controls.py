"""Check every isolated denominator prime on both rational packets in each control."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import csv
import runpy

HERE=Path(__file__).resolve().parent
source=runpy.run_path(str(HERE.parent/'forms/controls.py'))
K=source['KILL']; grids=K['grids'](K['seeds'],400)
rows=iter(csv.DictReader((HERE.parent/'lines/control_results.csv').open()))
counts=Counter(); samples={}

def val(x,p):
    if x==0: return float('inf')
    def integer(n):
        e=0
        while n%p==0: n//=p; e+=1
        return e
    return integer(x.numerator)-integer(x.denominator)

def residue(x,m): return (x.numerator*pow(x.denominator,-1,m))%m

def scale(D,field_disc):
    sf=field_disc//4 if field_disc%4==0 else field_disc
    square=isqrt(D//sf); assert sf*square**2==D
    v=1; p=2
    while p**3<=square:
        while square%(p**3)==0: v*=p; square//=p**3
        p+=1
    assert D%v**6==0
    return v

for number,(shifts,cols) in enumerate(grids,1):
    m,L,U,_,D=source['check_geometry'](shifts,cols)
    for _ in range(2):
        row=next(rows); assert (int(row['grid']),int(row['D']))==(number,D)
        v=scale(D,int(row['d'])); d=D//v**6; k=16*d
        perm=tuple(map(int,row['permutation'])); coords=[]
        for i,j in enumerate(perm):
            u=K['zcube'](U[i,j]); assert u is not None
            x,y=F(4*u,v**2),F(4*L[i,j],v**3)
            assert y*y==x**3+k; coords.append((x,y))
        assert sum(P[1]*Q[1] for P,Q in combinations(coords,2))==-k
        counts['packets']+=1
        for p in source['prime_factors'](v):
            poles=[i for i,(x,y) in enumerate(coords) if val(x,p)<0]
            if len(poles)!=1: continue
            c=poles[0]; a,b=[i for i in range(3) if i!=c]
            xa,ya=coords[a]; xb,yb=coords[b]; xc,yc=coords[c]
            e=-val(yc,p)//3; s=val(xa,p); t=val(ya+yb,p)
            assert e>=1 and s==val(xb,p) and t==3*e+3*s
            m0=p**(3*e); ratio=xb/xa; assert residue(ratio**3,m0)==1
            status='good' if (6*d)%p else 'excluded'; counts[status]+=1
            counts[('p',p,status)]+=1; z=residue(ratio,m0)
            if status=='good':
                label=('good-root', 'one' if z==1 else 'nontrivial', 'x=0' if s else 'unit x')
                counts[label]+=1
            else: label=('excluded',p)
            samples.setdefault(label,(number,perm,c,p,e,s,t,z,m0))
assert next(rows,None) is None and counts['packets']==800
for key in sorted(counts,key=str): print(key,counts[key])
for key,value in sorted(samples.items(),key=str): print('example',key,value)
