"""Finite labels when the standard projection has rank one."""
from collections import Counter
from itertools import product, permutations
from math import gcd
from degree_six import rectangles

def primitive(x):
    g=gcd(*x)
    if not g:return tuple(x)
    if next(a for a in x if a)<0:g=-g
    return tuple(a//g for a in x)

def cross(a,b):return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))

def simple_cases():
    yield '000112221',(1,1,2,1,1,-1,1,1,-1)
    yield '001110220',(1,1,1,-1,-1,-1,1,1,-2)
    yield '001120212',(1,2,-1,1,-1,-1,1,-1,2)

def study(mask,k):
    m=tuple(map(int,mask)); counts=Counter(); ex={}
    for p in product(range(3),repeat=9):
        # Unordered section labels can be put in order of first use.
        if p[0] or (2 in p and (1 not in p or p.index(1)>p.index(2))):continue
        if len(set(p))<2:continue
        if len(set(zip(k,p,m)))<9:continue
        n=len(set(p)); lamb=None
        for rect in rectangles:
            v=[0]*3
            for i,sign in zip(rect,(1,-1,-1,1)):v[p[i]]+=sign*k[i]
            v=primitive(v)
            if any(v):
                if lamb is None:lamb=v
                elif v!=lamb:break
        else:
            if lamb and sum(lamb)==0 and n==3:continue
            if any(m[i]==m[j] and p[i]==p[j] and k[i]*k[j]<0 for i in range(9) for j in range(i)):continue
            # Eliminate a necessary constant ratio between any two axial gaps.
            vec=[]
            for j in range(9):
                u=[0]*3; u[p[j]]=k[j]
                vec.append(tuple(k[j]*a for a in ((1,0),(0,1),(-1,-1))[m[j]])+(cross(lamb,u) if lamb else tuple(u)))
            diffs=[primitive(tuple(a-b for a,b in zip(vec[i],vec[j]))) for i,j in [(0,1),(0,2),(1,2),(0,3),(0,6),(3,6)]]
            if len(set(diffs[:3]))<3 or len(set(diffs[3:]))<3 or any(not any(v) for v in diffs):continue
            key=n,lamb;counts[key]+=1;ex[key]=p
    print(mask,counts,ex)

if __name__=='__main__':
    for mask,k in simple_cases():study(mask,k)
