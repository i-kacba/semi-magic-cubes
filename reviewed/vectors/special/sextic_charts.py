"""Generate the characteristic-11 sextic gap charts consumed by sextic_census.cpp."""
import sys
from itertools import product
from math import comb
from cover_census import group, symmetric, act
from collapsed_product import rref

P=11
N=18
G=group(P)
C=(8,9,10)
def vec(i):return [int(i==j) for j in range(N+1)]
def encode(v):
    n=0
    for a in v:n=n*P+a
    return n

# F_121 in the basis 1,w with w^2=-1 (11 is 3 modulo 4).
def add(a,b):return (a%P+b%P)%P+P*((a//P+b//P)%P)
def mult(a,b):
    return (a%P*(b%P)-a//P*(b//P))%P+P*((a%P*(b//P)+a//P*(b%P))%P)
def epow(a,n):
    r=1
    while n:
        if n&1:r=mult(r,a)
        n//=2;a=mult(a,a)
    return r
def conjugate(a):return a%P+P*(-(a//P)%P)
INF=P*P
def point(g,z):
    a,b,c,d=g
    x,y=(a,c) if z==INF else (add(mult(a,z),b),add(mult(c,z),d))
    return mult(x,epow(y,P*P-2)) if y else INF

def extra(stabil):
    orbits={frozenset(point(g,z) for g,k in stabil) for z in range(P)}
    orbits.add(frozenset(point(g,INF) for g,k in stabil))
    smallest=min(orbits,key=lambda o:(len(o),sorted(o)))
    if len(smallest)==1:
        z=next(iter(smallest)); w=0 if z!=0 else INF
        idx=(18,17,16,15);kind='double'
    elif len(smallest)==2:
        z,w=sorted(smallest);idx=(1,2,16,17);kind='split'
    else:
        z=next(z for z in range(P,P*P) if all(point(g,z) in (z,conjugate(z)) for g,k in stabil))
        w=conjugate(z);idx=(1,2);kind='nonsplit'
    a,c=(1,0) if z==INF else (z,1)
    b,d=(1,0) if w==INF else (w,1)
    rows=[]
    for i in idx:
        row=[]
        for j in range(N+1):
            t=0
            for k in range(max(0,i-N+j),min(i,j)+1):
                coeff=comb(j,k)*comb(N-j,i-k)%P
                t=add(t,mult(coeff,mult(mult(epow(a,k),epow(b,j-k)),
                                         mult(epow(c,i-k),epow(d,N-j-i+k)))))
            row.append(t)
        rows.append([x%P for x in row])
        if kind=='nonsplit': rows.append([x//P for x in row])
    return kind,rows

def matrix(g):
    return symmetric(g,N,P)

def lift_basis(L):
    cols=list(zip(*L))
    ix=[]
    for j in range(N+1):
        chosen=ix+[j]
        if not rref([cols[k] for k in chosen],[0]*7,P)[1]: ix=chosen
        if len(ix)==7:break
    assert len(ix)==7
    right=[]
    for i in range(7):
        a=rref([cols[k] for k in ix],[int(k==i) for k in range(7)],P)[0]
        v=[0]*(N+1)
        for k,t in zip(ix,a):v[k]=t
        right.append(v)
    return right,[k for k in range(N+1) if k not in ix]

def apply_rows(L,v):return [sum(a*b for a,b in zip(row,v))%P for row in L]

def output(kind,L,complement,targets):
    print(kind,len(targets))
    for row in L:print(*row)
    print(*complement)
    for t in targets:print(*t)

def main():
    maps='--maps' in sys.argv
    sector=0
    seen=set()
    central=[vec(i) for i in C]
    # The Frobenius subspace x^11 H_7 + y^11 H_7 supplies the invariant kernel.
    actions=[]
    for g in G:
        M=matrix(g)
        assert all(M[j][i]==0 for i in C for j in range(N+1) if j not in C)
        actions.append([[M[j][i] for i in C] for j in C])
    for c in product(range(P),repeat=3):
        if not any(c) or c in seen:continue
        stabil=[]
        for g,M in zip(G,actions):
            w=act(M,c,P)
            for k in range(1,P):
                v=tuple(k*t%P for t in w)
                if maps and v not in seen:
                    print('C',encode(v),sector,*g,pow(k,7,P))
                seen.add(v)
                if v==c:stabil.append((g,k))
        kind,rows=extra(stabil);L=central+rows
        right,complement=lift_basis(L)
        perms=[]
        for g,k in stabil:
            M=matrix(g)
            T=[apply_rows(L,[k*t%P for t in act(M,w,P)]) for w in right]
            offset=act(T,c+(0,)*4,P)
            assert tuple(offset[:3])==c
            # Verify the projection on every ambient coefficient, including
            # sections in its kernel. The affine action below then applies to
            # every actual gap with this central part.
            for j in range(N+1):
                assert act(T,[row[j] for row in L],P)==apply_rows(L,[k*t%P for t in M[j]])
            perms.append(([w[3:] for w in T[3:]],offset[3:],g,k))
        targets=[]
        chosen=set()
        for u in product(range(P),repeat=4):
            if u in chosen:continue
            targets.append(c+u)
            for A,b,g,k in perms:
                v=tuple((x+y)%P for x,y in zip(act(A,u,P),b))
                if maps and v not in chosen:
                    print('U',encode(v),sector,*g,pow(k,7,P))
                chosen.add(v)
        assert len(chosen)==P**4
        if not maps:output(kind,L,complement,targets)
        sector+=1
    L=central+[vec(i) for i in (18,17,16,15)]
    _,complement=lift_basis(L)
    targets=[(0,0,0,1,0,i,j) for i,j in product(range(P),repeat=2)
             if (i,j)==min((t*t*i%P,t**3*j%P) for t in range(1,P))]
    if not maps:output('zero',L,complement,targets)
if __name__=='__main__':main()
