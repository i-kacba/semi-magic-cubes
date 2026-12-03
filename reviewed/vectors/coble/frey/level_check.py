"""Residue certificates and the one relation among the 15 frame meridians."""
from itertools import combinations, combinations_with_replacement
from math import prod, isqrt
def primerange(start, stop):
    sieve = bytearray([1])*stop
    for q in range(2, isqrt(stop)+1):
        if sieve[q]:
            sieve[q*q::q] = bytes(1+(stop-1-q*q)//q)
    return (p for p in range(start,stop) if sieve[p])


def sqrt_mod(a,p):
    a %= p
    if not a:
        return 0
    if pow(a,(p-1)//2,p)!=1:
        return None
    h=p-1
    while h%2==0:
        h//=2
    if h==(p-1)//2:
        return pow(a,(p+1)//4,p)
    z=2
    while pow(z,(p-1)//2,p)==1:
        z+=1
    c=pow(z,h,p); r=pow(a,(h+1)//2,p); t=pow(a,h,p)
    m=((p-1)//h).bit_length()-1
    while t!=1:
        i=1
        while pow(t,1<<i,p)!=1:
            i+=1
        b=pow(c,1<<(m-i-1),p); r=r*b%p
        c=b*b%p; t=t*c%p; m=i
    return r

TRIPLES = list(combinations(range(6), 3))
FIXED = {(0,1,2), (0,1,3), (0,2,3), (1,2,3), (1,2,4), (1,2,5)}
DIVISORS = [t for t in TRIPLES if t not in FIXED] + [()]
MONOMIALS = list(combinations_with_replacement(range(5), 2))


def root(t):
    if not t:
        return (2,0,0,0,0)
    return (1, *[int(4 in t)-int(i in t) for i in range(4)])


def det(u,v,w):
    return sum(u[i]*(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3]) for i in range(3))


def kernel():
    basis = {}
    for i,t in enumerate(DIVISORS):
        r = root(t)
        row = [r[j]*r[k]%3 for j,k in MONOMIALS] + [int(i==j) for j in range(15)]
        for col,b in sorted(basis.items()):
            val = row[col]
            row = [(u-val*v)%3 for u,v in zip(row,b)]
        if any(row[:15]):
            col = next(j for j,v in enumerate(row) if v)
            basis[col] = [v*pow(row[col],-1,3)%3 for v in row]
        else:
            rel = row[15:]
    assert len(basis) == 14
    print('meridian rank 14, kernel',[(t,w) for t,w in zip(DIVISORS,rel) if w])


def symbols(p, om, s, P, Q):
    cube = lambda v: pow(v%p,(p-1)//3,p)==1
    S = sum(P)-sum(Q)
    E2 = sum(a*b for a,b in combinations(P,2))-sum(a*b for a,b in combinations(Q,2))
    E3 = prod(P)-prod(Q)
    if (s*s-E2*E2+4*S*E3)%p or not S*s%p:
        return
    M = [[(a-b)%p for b in Q] for a in P]
    if not all(cube(v) for row in M for v in row):
        return
    proposed=[S,s]
    for i,j in ((i,j) for i in range(3) for j in range(3)):
        L = prod(M[i][k] for k in range(3) if k!=j)+prod(M[k][j] for k in range(3) if k!=i)-S*M[i][j]
        proposed.append((L+s)*pow(2,-1,p))
    rho = (E2+s)*pow(2*S,-1,p)%p
    a = [(P[i]-rho)%p for i in (1,0,2)]
    b = [(rho-q)%p for q in Q]
    t = b[2]*b[1]*pow(a[0],-1,p)%p
    it = pow(t,-1,p)
    pts = [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,-b[2]*it,a[2]*it),(1,a[1]*it,-b[1]*it)]
    def ch(v):
        return (1,om,om*om%p).index(pow(v%p,(p-1)//3,p))
    vals = [ch(det(*(pts[j] for j in T))) if T else ch(s*it**2) for T in DIVISORS]
    sym = [sum(v*root(T)[j]*root(T)[k] for v,T in zip(vals,DIVISORS))%3 for j,k in MONOMIALS]
    covariants=[]
    brackets={T:det(*(pts[j] for j in T))%p for T in TRIPLES}
    for T in (T for T in TRIPLES if 0 in T):
        co=tuple(i for i in range(6) if i not in T)
        covariants.append(brackets[T]*brackets[co]*s*it**2%p)
    for m in range(5):
        for k,l in combinations([a for a in range(5) if a!=m],2):
            i,j=[a for a in range(5) if a not in (k,l,m)]
            triples=((i,k,l),(j,k,l),(k,m,5),(l,m,5),(m,i,j),(5,i,j))
            covariants.append(prod(brackets[tuple(sorted(T))] for T in triples)%p)
    noncubes=sum(not cube(v*pow(covariants[0],-1,p)) for v in covariants)
    assert bool(noncubes)==bool(any(sym))
    return t, vals, sym, list(map(ch,proposed)), noncubes


def search():
    done=set()
    bases={}
    def add(label, kind, v):
        B=bases.setdefault((label,kind),{})
        for k,r in sorted(B.items()):
            v=[(a-v[k]*b)%3 for a,b in zip(v,r)]
        if any(v):
            k=next(k for k,a in enumerate(v) if a)
            B[k]=[a*pow(v[k],-1,3)%3 for a in v]
    for p in primerange(19,1000000):
        if p%9!=1:
            continue
        m3=int(sqrt_mod(-3,p))
        if pow(m3,(p-1)//3,p)!=1:
            continue
        om=(m3-1)*pow(2,-1,p)%p
        for label,D in [('real cubic',-233349566335403570674885634751),('Eisenstein',-106875777024)]:
            if label in done and p>10000:
                continue
            s=sqrt_mod(D,p)
            if s is None:
                continue
            if label=='real cubic':
                P=(0,1147627,307173627); Q=(-373248,-4492125,-236029032)
            else:
                P=(0,297-216*om,513+216*om); Q=(1000,489+168*om,321-168*om)
            result=symbols(p,om,int(s),P,Q)
            if result is None: continue
            t,vals,sym,proposed,noncubes=result
            for kind, v in [('actual',sym),('proposed',proposed),('joint',sym+proposed)]:
                add(label,kind,v)
            if label not in done and ((label=='real cubic' and not any(proposed) and any(sym)) or (label=='Eisenstein' and not any(sym) and any(proposed))):
                print(label,'p, omega, sqrt(D), homothety t',p,om,s,t)
                print('15 cubic symbols',vals,'matrix in symmetric-square coordinates',sym,'proposed',proposed,'noncube covariant ratios',noncubes)
                done.add(label)
        if len(done)==2 and p>10000:
            break
    print('lower bounds', {i:len(b) for i,b in bases.items()})


if __name__ == '__main__':
    kernel()
    search()
