"""Singular residue balls for fixed branch points and value character pattern."""
from itertools import combinations,product
from kummer_models import *
from kummer_fields import run

def add(h,indices,w,scale):
    h=[v[:] for v in h]
    for (i,j),t in zip(indices,w):h[i][j]+=scale*t
    return h

def first(Q,p):
    h=[list(q[2]) for q in Q];J,I=linear(Q,h,p);f=evaluate(Q,h)
    z,K=rref(J,[-t//p for t in f],p)
    left=rref(list(zip(*J)),[0]*len(J),p)[1]
    n=len(K)
    def val(c):
        w=[a+sum(t*b for t,b in zip(c,k)) for a,k in zip(z,zip(*K))]
        F=evaluate(Q,add(h,I,w,p))
        return [sum(a*(t//(p*p)) for a,t in zip(row,F))%p for row in left]
    zero=(0,)*n;constant=val(zero)
    single=[];sq=[];mixed=[]
    for i in range(n):
        pos=[int(i==j) for j in range(n)];v=val(pos);w=val([-t for t in pos])
        single.append([(a-b)*pow(2,-1,p)%p for a,b in zip(v,w)])
        sq.append([(a-b-q)%p for a,b,q in zip(v,constant,single[i])])
    for i,j in combinations(range(n),2):
        v=val([int(k in (i,j)) for k in range(n)])
        mixed.append([(a-b-u-w-t-s)%p for a,b,u,w,t,s in zip(v,constant,single[i],single[j],sq[i],sq[j])])
    rows=[tuple(r) for r in zip(constant,*single,*sq,*mixed) if any(r)]
    for c in product(range(p),repeat=n):
        u=(1,)+c+tuple(t*t%p for t in c)+tuple(a*b%p for a,b in combinations(c,2))
        if all(sum(a*b for a,b in zip(r,u))%p==0 for r in rows):
            w=[a+sum(t*b for t,b in zip(c,k)) for a,k in zip(z,zip(*K))]
            yield add(h,I,[v%p for v in w],p)

def smith_mod(J,rhs,p,k):
    """Solve Jx=rhs mod p^k. Return a point and kernel directions mod p."""
    q=p**k
    M=[[v%q for v in r]+[y%q] for r,y in zip(zip(*J),rhs)]
    n=len(J);T=[[int(i==j) for j in range(n)] for i in range(n)]
    m=len(M)
    def val(x):
        if not x:return k
        e=0
        while x%p==0:e+=1;x//=p
        return e
    z=[];i=0
    while i<min(n,m):
        v,r,c=min((val(M[a][b]),a,b) for a in range(i,m) for b in range(i,n))
        if v==k:break
        M[r],M[i]=M[i],M[r]
        if c!=i:
            for row in M:row[i],row[c]=row[c],row[i]
            T[i],T[c]=T[c],T[i]
        t=p**v;row=M[i];f=pow(row[i]//t,-1,q)
        row[:]=[a*f%q for a in row]
        if row[-1]%t:return None
        z.append(row[-1]//t%p)
        for j in range(i+1,m):
            f=M[j][i]//t
            if f:M[j]=[(a-f*b)%q for a,b in zip(M[j],row)]
        for j in range(i+1,n):
            f=row[j]//t
            if f:T[j]=[(a-f*b)%p for a,b in zip(T[j],T[i])]
            row[j]=0
        i+=1
    if any(row[-1] for row in M[i:]):return None
    return [sum(a*b for a,b in zip(z,col))%p for col in zip(*T[:i])] if i else [0]*n,T[i:]

def explore(Q,p,limit):
    pool=list(first(Q,p));k=2
    print('layer',k,'viable',len(pool),flush=True)
    if not pool:return []
    while pool and k<limit:
        nxt=[]
        for h in pool:
            q=p**k;f=evaluate(Q,h)
            J,I=linear(Q,h,p)
            assert all(t%q==0 for t in f)
            z=smith_mod(J,[-t//q for t in f],p,min(k,4))
            if z is None:continue
            u,V=z
            for c in product(range(p),repeat=len(V)):
                w=[(a+sum(t*b for t,b in zip(c,col)))%p for a,col in zip(u,zip(*V))] if V else u
                nxt.append(add(h,I,w,q))
        pool=nxt;k+=1
        if k<=6 or k==limit:print('layer',k,'viable',len(pool),flush=True)
        if len(pool)>1000:raise ValueError('large singular family')
    return pool

if __name__=='__main__':
    import sys
    for i,l in enumerate(open(sys.argv[1])):
        if not l.startswith('seed '):continue
        (p,d,k,m,t,s),grid=parse_seed(l)
        if not (t and s==0):continue
        print('singular',i,p,d,k,m,t,flush=True)
        Q=[dictionary(p,d,k)[f] for f in grid]
        n=64
        lifted=explore(Q,p,n)
        if lifted:run(((i,(p,d,k,m),grid,h) for h in lifted),n)
