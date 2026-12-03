"""Orbit and local lifting classifier for the three-branch value census."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product
from math import comb
from collapsed_product import mul, rref
from cover_census import group, symmetric, act, normalize
from good_lifts import rectangles

PERMS=[tuple(3*j+i if tr else 3*i+j for i in r for j in c)
       for tr in (0,1) for r in permutations(range(3)) for c in permutations(range(3))]

@lru_cache(None)
def branch(p,kind):
    if kind==0:return ((0,1),(1,0),(-1,1))
    if kind==1:
        n=next(n for n in range(2,p) if pow(n,(p-1)//2,p)!=1)
        return ((1,0),(-n,0,1))
    c=next(c for c in range(1,p) if all((t**3+t+c)%p for t in range(p)))
    return ((c,1,0,1),)

@lru_cache(None)
def frames(p,kind,d):
    B=branch(p,kind)
    def orbit(g):
        return sorted(normalize(act(symmetric(g,len(f)-1,p),f,p),p) for f in B)
    orig=orbit((1,0,0,1))
    G=[g for g in group(p) if orbit(g)==orig]
    assert len(G)==(6,2,3)[kind]
    return [symmetric(g,d,p) for g in G]

def grid_key(grid,p):
    # The first value in lexicographic order selects the common projective scale.
    mini=None
    for perm in PERMS:
        a=grid[perm[0]]
        s=pow(next(v for v in a if v),-1,p)
        part=tuple(tuple(s*x%p for x in grid[i]) for i in perm)
        if mini is None or part<mini:mini=part
    return mini

def orbits(pool,p,kind,d):
    while pool:
        a=pool.pop()
        for M in frames(p,kind,d):
            pool.discard(grid_key([act(M,q,p) for q in a],p))
        yield a

@lru_cache(None)
def dictionary(p,d,kind):
    B=branch(p,kind);result={}
    for e in product(range(3),repeat=len(B)):
        L=[1]
        for f,j in zip(B,e):
            for _ in range(j):L=mul(L,f)
        m,r=divmod(d+1-len(L),3)
        if r or m<0:continue
        for lead in range(m+1):
            for low in product(range(p),repeat=lead):
                h=low+(1,)+(0,)*(m-lead)
                a=mul(L,mul(h,mul(h,h)))
                for c in range(1,p):
                    result[tuple(v*c%p for v in a)]=(e,c,h,tuple(L))
    return result

def polys(Q,h):
    return [mul(L,[c*t for t in mul(v,mul(v,v))]) for (e,c,_,L),v in zip(Q,h)]

def evaluate(Q,h):
    return rectangles(polys(Q,h))

def linear(Q,h,p):
    D=len(polys(Q,h)[0])-1
    J=[];indices=[]
    for i,((_,c,_,L),v) in enumerate(zip(Q,h)):
        z=[3*c*t for t in mul(L,mul(v,v))]
        for k in range(len(v)):
            b=[[0]*(D+1) for _ in Q]
            b[i][k:k+len(z)]=z
            J.append(rectangles(b))
            indices.append((i,k))
    # Fix common scaling by one coefficient unit in the first factor.
    fix=next(i for i,v in enumerate(h[0]) if v%p)
    del J[fix];del indices[fix]
    return J,indices

def classify(grid,p,d,kind,maxdigits=5):
    Q=[dictionary(p,d,kind)[f] for f in grid]
    h=[list(q[2]) for q in Q]
    f=evaluate(Q,h)
    J,I=linear(Q,h,p);ker=rref(J,[0]*len(f),p)[1]
    modulus=p
    for k in range(2,maxdigits+1):
        assert not any(t%modulus for t in f)
        sol=rref(J,[-t//modulus for t in f],p)
        if sol is None:return len(ker),k
        if ker:return len(ker),0
        for (i,j),v in zip(I,sol[0]):h[i][j]+=modulus*v
        modulus*=p
        f=evaluate(Q,h)
    return 0,-1

def read(files):
    cases=defaultdict(set)
    for name in files:
        for l in open(name):
            if not l.startswith('grid '):continue
            _,p,d,k,m,*f=l.split();p,d,k,m=map(int,(p,d,k,m))
            a=[tuple(int(z,16) for z in v) for v in f]
            cases[p,d,k,m].add(grid_key(a,p))
    return cases

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files',nargs='+')
    parser.add_argument('--seeds',action='store_true')
    a=parser.parse_args()
    for (p,d,k,m),pool in sorted(read(a.files).items()):
        result=Counter()
        for seed in sorted(orbits(pool,p,k,d)):
            stats=classify(seed,p,d,k);result[stats]+=1
            if a.seeds:print('seed',p,d,k,m,*stats,*(''.join(format(t,'x') for t in f) for f in seed))
        print('local',p,d,k,m,sorted(result.items()),flush=True)
