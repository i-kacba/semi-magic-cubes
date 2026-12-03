"""Recognize rigid normalized value grids from their p-adic coefficients."""
import argparse
from fractions import Fraction
from math import gcd,isqrt,lcm
from kummer_lifts import *

def reconstruct(t,N):
    a,b=N,t%N;c,d=0,1;bound=isqrt(N//2)
    while b>bound:
        q=a//b;a,b=b,a-q*b;c,d=d,c-q*d
    if not d or abs(d)>bound or gcd(b,d)!=1 or gcd(N,d)!=1:return None
    return Fraction(b,d)

def digits(Q,p,n,factors=False):
    h=[list(q[2]) for q in Q];J,I=linear(Q,h,p)
    f=evaluate(Q,h)
    # Construct a finite-field left inverse on independent equation coordinates.
    rows=list(zip(*J))
    A=[list(r)+[i] for i,r in enumerate(rows)]
    piv=[]
    for j in range(len(J)):
        k=len(piv)
        z=next((i for i in range(k,len(A)) if A[i][j]%p),None)
        if z is None:continue
        A[k],A[z]=A[z],A[k];piv.append(A[k][-1])
        for i in range(k+1,len(A)):
            c=A[i][j]*pow(A[k][j],-1,p)%p
            for b in range(j,len(J)):A[i][b]=(A[i][b]-c*A[k][b])%p
    assert len(piv)==len(J)
    sub=[[col[i] for i in piv] for col in J]
    basis=[rref(sub,[int(i==j) for i in range(len(J))],p)[0] for j in range(len(J))]
    modulus=p
    for _ in range(1,n):
        values=[-f[i]//modulus%p for i in piv]
        z=[sum(u*v for u,v in zip(row,values))%p for row in zip(*basis)]
        if any((v//modulus+sum(col[i]*t for col,t in zip(J,z)))%p for i,v in enumerate(f)):return modulus,None
        for (i,j),v in zip(I,z):h[i][j]+=modulus*v
        modulus*=p;f=evaluate(Q,h)
    return modulus,h if factors else polys(Q,h)

def parse_seed(l):
    _,p,d,k,m,t,s,*v=l.split("#",1)[0].split()
    return tuple(map(int,(p,d,k,m,t,s))),[tuple(int(c,16) for c in f) for f in v]

def fractions(forms,N):
    c=next(x for x in forms[0] if x%N and gcd(x,N)==1)
    return [[reconstruct(t*pow(c,-1,N),N) for t in f] for f in forms]

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('seeds');parser.add_argument('--digits',default=32,type=int)
    args=parser.parse_args()
    for i,l in enumerate(open(args.seeds)):
        if not l.startswith('seed '):continue
        (p,d,k,m,t,s),grid=parse_seed(l)
        if (t,s)!=(0,-1):continue
        Q=[dictionary(p,d,k)[f] for f in grid]
        N,F=digits(Q,p,args.digits)
        if F is None:print('dies',i,p,d,k,m,N*p,flush=True);continue
        grid=fractions(F,N)
        rat=not any(v is None or max(abs(v.numerator),v.denominator)>isqrt(isqrt(N)) for f in grid for v in f)
        if rat:
            den=lcm(*(v.denominator for f in grid for v in f))
            a=[[int(den*v) for v in f] for f in grid]
            assert not any(rectangles(a))
            print('rational',i,p,d,k,m,*(','.join(map(str,f)) for f in a),flush=True)
        else:print('extension',i,p,d,k,m,flush=True)
