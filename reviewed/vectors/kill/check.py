"""Exact controls. Run with python -B; counts use distinct positive eight-cube grids."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod, isqrt
from pathlib import Path
from collections import Counter
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'foundations'))
from check import grids, zcube, e2, icbrt, search_zero, cube_in_field

I = range(3)
seeds = Path(__file__).resolve().parents[3] / "evidence/seeds-20000.txt"

def mul(z, w, D):
    a,b=z; c,d=w
    return (a*c+D*b*d, a*d+b*c)

def inspect(P, Q):
    S, B, C = sum(P)-sum(Q), e2(P)-e2(Q), prod(P)-prod(Q)
    D = B*B-4*S*C
    M = {(i,j): P[i]-Q[j] for i,j in product(I,repeat=2)}
    U, L, roots = {}, {}, {}
    for (i,j), m in M.items():
        r=prod(M[i,l] for l in I if l!=j)
        c=prod(M[k,j] for k in I if k!=i)
        U[i,j],L[i,j] = r*c, r+c-S*m
        assert L[i,j]**2-4*U[i,j]==D
        roots[i,j]=zcube(U[i,j])
        p,q=2*S*P[i]-B,2*S*Q[j]-B
        assert mul((p,-1),(q,1),D) == (2*S*m*L[i,j],2*S*m)
    count=0
    for perm in permutations(I):
        J=[(i,perm[i]) for i in I]
        g=(1,0)
        for k in J: g=mul(g,(L[k],1),D)
        sides=[]
        for i,k in combinations(I,2):
            a=M[i,perm[k]]*M[k,perm[i]]
            sides.append(a)
            assert L[J[i]]+L[J[k]] == -2*a
        a,b,c=sides
        assert D==(a+b-c)**2-4*a*b
        assert g==(8*a*b*c,0)
        if all(roots[k] is not None for k in J):
            assert all(zcube(s) is not None for s in sides)
            check_heron_lift(*map(zcube,sides))
            count+=1
    if D>0:
        high={k for k in L if L[k]>0}
        assert len(high)==3 and (len({i for i,j in high})==1 or len({j for i,j in high})==1)
    return D, roots, count, (S,B,M,L)

def add_points(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z and y==-w: return None
    slope=F(3*x*x,2*y) if P==Q else F(w-y,z-x)
    x3=slope**2-x-z
    return x3,slope*(x-x3)-y

def dual(P,K):
    x,y=P
    return F(x**3-108*K,9*x*x), F(y*(x**3+216*K),27*x**3)

def check_heron_lift(a,b,c):
    s,t,r=a+b+c,a*b+a*c+b*c,a*b*c
    h=s*s-t; n=s**3-s*t-r
    D=(a**3+b**3-c**3)**2-4*(a*b)**3
    assert 4*h**3-3*n**2==D
    assert h**3>D and h**3>-2*D and n>0
    Z=[(4*j*k,4*(i**3-j**3-k**3)) for i,j,k in ((a,b,c),(b,a,c),(c,b,a))]
    rhs=dual((12*h,-36*n),16*D)
    assert rhs==add_points(add_points(Z[0],Z[1]),Z[2])
    return 12*h,-36*n

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def rank_add(basis,row):
    r=list(row)
    for i,b in sorted(basis.items()):
        c=r[i]; r=[(x-c*y)%3 for x,y in zip(r,b)]
    if not any(r): return False
    i=next(i for i,v in enumerate(r) if v); sc=r[i]
    basis[i]=[x*sc%3 for x in r]
    return True

def local_witness(P,Q,D,aux):
    S,B,M,L=aux
    bad=M[2,2]
    mark=[4*S*(2*S*t-B) for t in (*P,*Q)]
    basis={}; cert=[]
    for p in range(7,40000,6):
        if not prime(p) or (S*D*prod(M.values()))%p==0 or pow(bad,(p-1)//3,p)!=1: continue
        ds=next((x for x in range(1,p) if x*x%p==D%p),None)
        if ds is None: continue
        om=next(pow(k,(p-1)//3,p) for k in range(2,p) if pow(k,(p-1)//3,p)!=1)
        ch=lambda x: (1,om,om*om%p).index(pow(x%p,(p-1)//3,p))
        vals=[ch(y-4*S*ds) for y in mark]
        assert (sum(vals[:3])-sum(vals[3:]))%3==0
        for (i,j),l in L.items(): assert ch(4*(l+ds))==(vals[i]-vals[j+3])%3
        if rank_add(basis,vals): cert.append((p,ds,om,vals))
        if len(basis)==5: break
    assert len(basis)==5
    return cert

def field_grid_checks(P,Q,D,aux):
    S,B,M,L=aux
    bad=M[2,2]; perms=list(permutations(I)); basis={}; cert=[]
    for p in range(7,30000,6):
        if not prime(p) or (S*D*prod(M.values()))%p==0 or pow(bad,(p-1)//3,p)!=1: continue
        ds=next((x for x in range(1,p) if (x*x+3*D)%p==0),None)
        if ds is None: continue
        om=next(pow(k,(p-1)//3,p) for k in range(2,p) if pow(k,(p-1)//3,p)!=1)
        ch=lambda x: (1,om,om*om%p).index(pow(x%p,(p-1)//3,p))
        # Choose reductions of the positive cube roots. Eight already lie in Q.
        gc={k: zcube(v) for k,v in M.items()}; gc[2,2]=next(k for k in range(1,p) if k**3%p==bad%p)
        pts=[]
        for perm in perms:
            a,b,c=(gc[i,perm[k]]*gc[k,perm[i]]%p for i,k in combinations(I,2))
            s=a+b+c; t=a*b+a*c+b*c; h=s*s-t; n=s**3-s*t-a*b*c
            x,y=12*h%p,-36*n%p
            assert (y*y-x**3+432*D)%p==0
            pts.append((x,y))
        def plus(U,V):
            if U is None: return V
            if V is None: return U
            x,y=U; z,w=V
            if x==z and (y+w)%p==0: return None
            sl=(3*x*x*pow(2*y,-1,p) if U==V else (w-y)*pow(z-x,-1,p))%p
            X=(sl*sl-x-z)%p
            return X,(sl*(x-X)-y)%p
        total=None
        for k,(x,y) in enumerate(pts):
            total=plus(total,(x,y if k in (0,3,4) else -y%p))
        assert total is None
        if any((y+12*ds)%p==0 for x,y in pts): continue
        row=[ch(y+12*ds) for x,y in pts]
        if rank_add(basis,row): cert.append((p,ds,om,gc[2,2],row))
        if len(basis)==5: break
    assert len(basis)==5
    return cert

def check_cross_classes(D, roots, aux):
    S,B,M,L=aux
    collision_count=0
    for ij,u in roots.items():
        if u is None: continue
        l=L[ij]; f=lambda t:t**3-3*u*t-l
        turning=isqrt(u); bound=2*turning+icbrt(abs(l))+4
        ts=[t for lo,hi,direction in ((-bound,-turning-1,1),(-turning,turning,-1),(turning+1,bound,1))
              for t in search_zero(f,lo,hi,direction)]
        assert bool(ts)==cube_in_field((4*l,4),4*u,D)
        for t in ts:
            assert D==(t*t-u)**2*(t*t-4*u)
            if D>0: assert t*t-u>3*u
        collision_count+=bool(ts)
    return collision_count

def check_order(P,Q):
    ps,qs=sorted(P),sorted(Q,reverse=True)
    ms={(i,j):ps[i]-qs[j] for i,j in product(I,repeat=2)}
    scale=10**12; bounds={}
    for perm in permutations(I):
        lo=[icbrt(ms[i,perm[k]]*ms[k,perm[i]]*scale**3) for i,k in combinations(I,2)]
        h=lambda v: sum(x*x for x in v)+sum(a*b for a,b in combinations(v,2))
        bounds[perm]=(h(lo),h([x+1 for x in lo]))
    for perm,interval in bounds.items():
        for i,k in combinations(I,2):
            if perm[i]>perm[k]: continue
            q=list(perm); q[i],q[k]=q[k],q[i]
            assert interval[0]>bounds[tuple(q)][1]

def check_total_lift(P,Q,D,aux,p):
    S,B,M,L=aux; K=16*S*S*D%p
    if K==0 or prod(M.values())%p==0: return False
    def quad(A,B): return tuple(n%p for n in mul(A,B,K))
    def inverse(A):
        a,b=A; d=pow((a*a-K*b*b)%p,-1,p)
        return a*d%p,-b*d%p
    def root(n): return pow(n%p,(2*p-1)//3,p)
    pts=[]
    for i,t in enumerate((*P,*Q)):
        v=prod(root(M[i,j]) for j in I) if i<3 else prod(root(M[j,i-3]) for j in I)
        pts.append((4*S*v%p,4*S*(2*S*t-B)%p))
    z=(-prod(x for x,y in pts[3:])%p,0)
    U=pts[0]
    for k,(v,w) in enumerate(pts[1:],1):
        if k>=3: w=-w%p
        x,y=U
        if v==x: return False
        sl=(w-y)*pow(v-x,-1,p)%p; intercept=(y-sl*x)%p
        if (intercept**2-K)%p==0: return False
        X=(sl*sl-x-v)%p; U=(X,(sl*(x-X)-y)%p)
        z=quad(z,quad((-X,0),inverse((intercept,1))))
    assert quad(z,quad(z,z))==(U[1],1)
    a,b=z
    if not b: return False
    u,v=3*pow(b,-1,p)%p,9*a*pow(b,-1,p)%p
    assert (v*v-u**3+27*K)%p==0
    assert U==((u**3-108*K)*pow(9*u*u,-1,p)%p,v*(u**3+216*K)*pow(27*u**3,-1,p)%p)
    return True

if __name__=='__main__':
    for t,D,Lval in ((3,49,9),(4,1568,40)):
        assert t**3-6*t==Lval and D==(t*t-2)**2*(t*t-8)
        assert cube_in_field((4*Lval,4),8,D)
    counts=Counter()
    for n,(P,Q) in enumerate(grids(str(seeds),400)):
        D,roots,ct,aux=inspect(P,Q)
        check_order(P,Q)
        counts['trivial rational companion classes']+=check_cross_classes(D,roots,aux)
        for p in (1013,1019): counts['Miller successful specializations']+=check_total_lift(P,Q,D,aux,p)
        counts['grids']+=1; counts['D positive']+=D>0
        counts['rational companion points',sum(v is not None for v in roots.values())]+=1
        counts['rational triples',ct]+=1
        if n==0:
            print('first control',P,Q,'D',D,'bad',aux[2][2,2])
            print('independence witnesses',local_witness(P,Q,D,aux))
            print('companion lift witnesses',field_grid_checks(P,Q,D,aux))
    print(counts)
