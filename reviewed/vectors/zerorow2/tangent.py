"""Formal Jacobian logarithm modulo p^2 by Riemann--Roch at the two infinities."""
from math import comb
from fractions import Fraction


def solve(rows, rhs, modulus, p):
    n = len(rows)
    mat = [[v % modulus for v in row]+[z % modulus] for row,z in zip(rows,rhs)]
    for i in range(n):
        k=next((k for k in range(i,n) if mat[k][i]%p),None)
        if k is None:
            return None
        mat[k],mat[i]=mat[i],mat[k]
        inv=pow(mat[i][i],-1,modulus)
        mat[i]=[inv*x%modulus for x in mat[i]]
        for k in range(n):
            if k!=i and mat[k][i]:
                q=mat[k][i]
                mat[k]=[(x-q*y)%modulus for x,y in zip(mat[k],mat[i])]
    return [r[-1] for r in mat]


def square_series(f, first, n, m):
    s=[first % m]
    for j in range(1,n+1):
        s.append(((f[j] if j<len(f) else 0)-sum(s[i]*s[j-i] for i in range(1,j)))*
                 pow(2*first,-1,m)%m)
    return s


def direction(a,l,D,h,p,limit=120):
    """P=(a,h) on the integral sextic x^6-2*l*x^3+D."""
    m=p*p
    assert (h*h-a**6+2*l*a**3-D)==0 and h%p
    N=limit+2
    xp=[[int(i==0) for i in range(N+1)]]
    for k in range(N):
        old=xp[-1]
        xp.append([(a*v+(old[i-1] if i else 0))%m for i,v in enumerate(old)])
    f=[(v-2*l*w+(D if i==0 else 0))%m for i,(v,w) in enumerate(zip(xp[6],xp[3]))]
    hs=square_series(f,h,N,m)
    rev=square_series([1,0,0,-2*l,0,0,D],1,N,m)
    basis=[xp[0]]
    for n in range(3,limit+1):
        j=n-3
        basis.append([(sum(xp[j][u]*hs[k-u] for u in range(min(j,k)+1))
                        +sum(rev[i]*xp[n-i][k] for i in range(0,n+1,3)))%m for k in range(N+1)])
        # n(P-infinity) principal iff this unique normalized pencil member has
        # vanishing coefficients at orders n-2,n-1 modulo p.
        rows=[[v[k] for v in basis] for k in list(range(n-2))+[n]]
        weights=solve(rows,[0]*(n-2)+[1],m,p)
        if weights is None:
            continue
        lead=[sum(c*v[k] for c,v in zip(weights,basis))%m for k in range(n-2,n+2)]
        A,B,C,E=lead
        if A%p or B%p: continue
        assert C==1
        product=A
        total=(-B+E*A)%m
        invh=pow(h,-1,m)
        first=(-total*invh-product*hs[1]*invh**2)%m
        second=(a*first+product*invh)%m
        assert first%p==second%p==0
        return n,lead,(first//p,second//p)
    return None

if __name__=='__main__':
    cases=[(-23,3,-45,-23,56,[5,7,17]),(-107,12,370,-6848,1304,[5,17,19]),(96,9,-272,69984,999,[7,11,13,17,19,29,37])]
    for d,a,l,D,h,primes in cases:
        for p in primes:
            if h%p:
                data=direction(a,l,D,h,p,50)
                if data:
                    n,co,(v,w)=data
                    print(d,p,n,co,(v,w),'exceptional abscissa',w*pow(v,-1,p)%p if v else 'infinity',flush=True)
