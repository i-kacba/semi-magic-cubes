"""Intrinsic point frames for the cyclic three-branch images."""
from kummer_fields import *
from math import factorial
from itertools import combinations
def falling(a,k):
    return 0 if a<k else factorial(a)//factorial(a-k)

def covar(f,g,k,N):
    m=len(f)-1;n=len(g)-1
    v=[0]*(m+n-2*k+1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            z=i+j-k
            if z<0 or z>=len(v):continue
            u=sum((-1)**l*comb(k,l)*falling(i,k-l)*falling(m-i,l)*falling(j,l)*falling(n-j,k-l) for l in range(k+1))
            v[z]=(v[z]+a*b*u)%N
    return v

def change(f,G,N):
    a,b,c,d=G;m=len(f)-1
    v=[0]*(m+1)
    for j,t in enumerate(f):
        for l in range(j+1):
            for k in range(m-j+1):
                v[l+k]=(v[l+k]+t*comb(j,l)*a**l*b**(j-l)*comb(m-j,k)*c**k*d**(m-j-k))%N
    return v

def fix(f,p,N):
    s=next(t for t in f if t%p)
    return [t*pow(s,-1,N)%N for t in f],s

def pointed(Q,h,H,p,N):
    pool=[H]+h
    # Each h_i and the unlabelled cubic H is recovered projectively
    # from the divisors of the ordered value sections and their branch locus.
    points=[];seen=set()
    def scan():
        for f,g in combinations(pool,2):
            a,b=len(f)-1,len(g)-1
            if abs(a-b)!=1:continue
            L=covar(f,g,min(a,b),N)
            if not any(t%p for t in L):continue
            L,_=fix(L,p,N)
            key=tuple(t%p for t in L)
            if key in seen:continue
            seen.add(key);points.append((L[0],-L[1]))
            if len(points)==3:return True
        return False
    if not scan():
        more=[]
        for f,g in combinations(pool,2):
            a,b=len(f)-1,len(g)-1
            for k in range(1,min(a,b)+1):
                if a+b-2*k in (1,2,3,4):more.append(covar(f,g,k,N))
        pool+=more
        if not scan():raise ValueError('no unit frame')
    # Columns are points at infinity and zero. Scale to send 1 to third point.
    (a,c),(b,d),(u,v)=points
    det=lambda a,b,c,d:(a*d-b*c)%N
    r=det(u,b,v,d);s=det(a,u,c,v)
    return (a*r%N,b*s%N,c*r%N,d*s%N)

def recognized_frame(i,stats,grid,n):
    p,d,k,m=stats;s=branch(p,k)
    Q=[dictionary(p,d,k)[f] for f in grid]
    # These actual cyclic models have the same residual exponent at all three places.
    assert all(len(set(q[0]))==1 for q in Q)
    H=[1]
    for v in s:H=mul(H,v)
    N,h=digits(Q,p,n,True);assert h is not None
    G=pointed(Q,h,H,p,N)
    B,l=fix(change(H,G,N),p,N)
    hs=[];coeff=[]
    for (_,c,_,_),v,q in zip(Q,h,Q):
        w,b=fix(change(v,G,N),p,N)
        hs.append(w);coeff.append(c*b**3*pow(l,q[0][0],N)%N)
    coeff=[v*pow(coeff[0],-1,N)%N for v in coeff]
    flat=B+coeff+sum(hs,[])
    f,vals=recognize(flat,p,N,n)
    if f is None:
        print('unknown',i,*stats,flush=True);return
    B=vals[:4];A=vals[4:]
    Q2=[]
    for q in Q:
        L=[1]
        for j in range(q[0][0]):L=mul(L,B)
        Q2.append((q[0],q[1],q[2],L))
    F,h=factors(A,[len(v) for v in hs],Q2)
    assert not any(rectangles(F))
    print('framed',i,*stats,encode(f),*map(encode,B),*map(encode,A),flush=True)

if __name__=='__main__':
    import sys
    for i,l in enumerate(open(sys.argv[1])):
        if not l.startswith('seed '):continue
        (p,d,k,m,t,s),grid=parse_seed(l)
        if m==1 and (t,s)==(0,-1):
            try:recognized_frame(i,(p,d,k,m),grid,150)
            except ValueError as err:print('open',i,str(err),flush=True)
