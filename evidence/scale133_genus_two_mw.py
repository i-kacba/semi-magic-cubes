"""Mordell-Weil sieve on H1 in the 2-adic coordinates of the two known points.

At each good prime use the full image of the mod-p row on every degree-one
embedding of the pure cubic field, with a single common row for all embeddings.
"""
from functools import lru_cache
from fractions import Fraction
from itertools import product
from independence import P, Q, h_points, md
from scale133_genus_two_parity import primes


def local(p, m, candidates, branches=None):
    known,A,B=h_points(1)
    k=md(Fraction(A,B)-2,p)
    cubes=[[] for _ in range(p)]
    sq=[[] for _ in range(p)]
    for x in range(p):
        cubes[x**3%p].append(x)
        sq[x*x%p].append(x)
    taus=cubes[B%p]
    if not taus: return candidates
    group=[None]+[(x,y) for x in range(p) for y in sq[(x**3+(3*x-k)**2)%p]]
    odd=len(group)
    while odd%2==0: odd//=2
    if odd==len(group): return candidates

    def add(a,b):
        if a is None: return b
        if b is None: return a
        x,y=a
        X,Y=b
        if x==X:
            if (y+Y)%p==0: return None
            lam=(3*x*x+18*x-6*k)*pow(2*y,-1,p)%p
        else: lam=(Y-y)*pow(X-x,-1,p)%p
        xx=(lam*lam-x-X-9)%p
        return xx,(lam*(x-xx)-y)%p

    def mul(n,a):
        b=None
        while n:
            if n&1: b=add(b,a)
            a=add(a,a)
            n//=2
        return b

    @lru_cache(None)
    def primary(a): return mul(odd,a)
    sylow={primary(a) for a in group}
    assert len(sylow)*odd==len(group)
    sub={mul(m,a) for a in sylow}
    cos={}
    for a in sylow:
        if a not in cos:
            for b in sub: cos[add(a,b)]=a
    zero=cos[None]
    def image(u,h,tau):
        if u is None or u==0: return None  # infinity or 3-torsion in E
        if (u+tau)%p==0: return None  # pole maps to the identity
        x=k*tau*u*pow(u+tau,-2,p)%p
        y=k*h*pow(u+tau,-3,p)%p
        assert (y*y-(x**3+(3*x-k)**2))%p==0
        return primary((x,y))

    null=(zero,)*len(taus)
    bases={null:{None}}
    ok={null}
    for s in range(p):
        for x,y,z in product(cubes[s],cubes[(s+P)%p],cubes[(s+Q)%p]):
            u=x*y*pow(z,-1,p)%p if z else None
            h=(2*s+P-u**3)%p if u is not None else 0
            key=tuple(cos[image(u,h,tau)] for tau in taus)
            ok.add(key)
            if branches is not None: bases.setdefault(key,set()).add(s)

    def multiples(a):
        res=[None]
        for j in range(1,m): res.append(add(res[-1],a))
        return res
    tables=[]
    for tau in taus:
        imgs=[]
        for u,h in known:
            pt=None if u.denominator%p==0 else image(md(u,p),md(h,p),tau)
            imgs.append(multiples(pt))
        tables.append(imgs)
    if branches is not None:
        for i,j in candidates:
            key=tuple(cos[add(a[i],b[j])] for a,b in tables)
            branches[(i,j)]=bases.get(key,set())
    return {(i,j) for i,j in candidates
            if tuple(cos[add(a[i],b[j])] for a,b in tables) in ok}


def sieve(m, prime_list):
    rows=set(product(range(m),repeat=2))
    for p in prime_list:
        if (6*P*Q*(Q-P))%p==0: continue
        new=local(p,m,rows)
        assert {(0,0),(1,0),(0,1)}<=new
        if len(new)<len(rows):
            print(p,len(new),flush=True)
            rows=new
    counts=[sum((i%2,j%2)==(a,b) for i,j in rows) for a,b in product(range(2),repeat=2)]
    print('surviving classes',len(rows),'/',m*m,'counts in parity order 00,01,10,11:',counts)
    print('classes:',sorted(rows) if len(rows)<100 else 'see exact computation')
    return rows

def lift():
    small=(103,197,401,409,439,571,1213,1321,1741)
    large=(1213,3517,15919,16927,19531,23593,28669,38791,38821,41149,
           47059,48541,48817,49297,57301,63421,67891)
    expected={(0,0),(1,0),(0,1)}
    keep=sieve(64,small)
    assert keep==expected
    for m in (128,256,512,1024,2048,4096,8192,16384):
        keep={(a+i*(m//2),b+j*(m//2)) for a,b in keep for i,j in product(range(2),repeat=2)}
        for p in large:
            keep=local(p,m,keep)
            if keep==expected:break
        assert expected<=keep
        assert keep==expected if m<=8192 else len(keep)==12
        print('full projective row, modulus',m,'survivors',len(keep),flush=True)

if __name__=='__main__':
    import sys
    if sys.argv[1:] == ['--lift']: lift()
    else: sieve(int(sys.argv[1]),primes(int(sys.argv[2])))
