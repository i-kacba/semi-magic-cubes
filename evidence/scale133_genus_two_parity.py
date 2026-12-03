"""Parity of images of coherent fixed-gap rows on the elliptic quotients.

Over a good degree-one prime of the cubic field, evaluate all rational
2-descent characters x-e on E, including O and the tangent value at (e,0).
"""
from fractions import Fraction
from itertools import product
from math import isqrt
from independence import P, Q, h_points, md, legendre

def primes(B):
    return [p for p in range(5,B+1) if all(p % n for n in range(2,isqrt(p)+1))]

def local(p):
    C=[[] for _ in range(p)]
    for x in range(p):
        C[pow(x,3,p)].append(x)
    S=[s for s in range(p) if C[s] and C[(s+P)%p] and C[(s+Q)%p]]
    funcs=[]
    ab=[]
    for j in (1,2,3):
        pts,A,B=h_points(j)
        k=md(Fraction(A,B)-2,p)
        roots=[e for e in range(p) if (e**3+(3*e-k)**2)%p==0]
        taus=C[B%p]
        def parity(u,y,k=k,roots=roots,taus=taus):
            bits=0
            for tau in taus:
                for e in roots[:2]:
                    bits*=2
                    if u is None or u%p==0 or (u+tau)%p==0:
                        continue
                    xe=k*tau*u*pow(u+tau,-2,p)%p
                    we=k*y*pow(u+tau,-3,p)%p
                    assert (we**2-xe**3-(3*xe-k)**2)%p==0
                    a=xe-e if xe!=e else 3*e**2+18*e-6*k
                    assert a%p
                    bits+=legendre(a,p)
            return bits
        funcs.append(parity)
        ab.append([parity(None,0) if u.denominator%p==0 or y.denominator%p==0
                   else parity(md(u,p),md(y,p)) for u,y in pts])
    states={(0,0,0)}
    ds=[P,Q,P+Q]
    for s in S:
        for x,y,z in product(C[s],C[(s+P)%p],C[(s+Q)%p]):
            vec=[]
            for (a,b,c),d,fn in zip([(x,y,z),(x,z,y),(y,z,x)],ds,funcs):
                u=a*b*pow(c,-1,p)%p if c else None
                vec.append(fn(u,0 if u is None else (2*s+d-u**3)%p))
            states.add(tuple(vec))
    ans=[]
    for m in product(range(4),repeat=3):
        vec=tuple((a if n&1 else 0)^(b if n&2 else 0) for n,(a,b) in zip(m,ab))
        if vec in states:
            ans.append(m)
    return states,ab,set(ans)

def main(B):
    allowed=set(product(range(4),repeat=3))
    for p in primes(B):
        if (6*P*Q*(Q-P))%p==0: continue
        states,ab,good=local(p)
        if allowed-good:
            allowed &= good
            print(p,'available local rows in character coordinates',len(states),'images A,B',ab,'surviving joint classes',len(allowed),flush=True)
    print('survivors:',sorted(allowed))
    print('single H1 classes:',sorted({c[0] for c in allowed}))

if __name__=='__main__':
    import sys
    main(int(sys.argv[1]) if len(sys.argv)>1 else 300)
