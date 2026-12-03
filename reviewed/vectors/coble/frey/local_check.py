"""Exact local tests for the specified hexahedral cubic, using only Python's standard library."""
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'foundations'))
from check import grids, zcube

SEEDS = (Path(__file__).resolve().parents[4] / '2026-11-29-read-https-lefttosolve-com-p-ca2093da'
         / 'open-math-agents/.oma/semi-magic-cubes/seeds-20000.txt')


def ordp(n, p):
    if not n:
        raise ValueError('valuation needs more precision')
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**i * v * det([row[:i] + row[i+1:] for row in a[1:]])
               for i, v in enumerate(a[0]))


def data(P, Q):
    S = sum(P)-sum(Q)
    e2 = lambda v: sum(a*b for a,b in combinations(v, 2))
    D = (e2(P)-e2(Q))**2 - 4*S*(prod(P)-prod(Q))
    return S, D, [a-b for a in P for b in Q], list(P)+[a+S for a in Q]


def basis(y, p, modulus):
    j,k = next((j,k) for j,k in combinations(range(6),2) if (y[j]-y[k]) % p)
    free = [i for i in range(6) if i not in (j,k)]
    rows = []
    for i in free:
        v = [0]*6
        v[i] = 1
        v[j] = (y[k]-y[i])*pow(y[j]-y[k],-1,modulus) % modulus
        v[k] = (-1-v[j]) % modulus
        rows.append(v)
    return free, rows


def evaluate(B, c, m):
    x = [sum(a*b for a,b in zip(c,col)) % m for col in zip(*B)]
    f = sum(u**3 for u in x) % m
    grad = [sum(3*u*u*v for u,v in zip(x,row)) % m for row in B]
    H = [[sum(6*u*v*w for u,v,w in zip(x,r,s)) % m for s in B] for r in B]
    return f, grad, H


def projective(p, n):
    for i in range(n):
        for tail in product(range(p), repeat=n-i-1):
            yield (0,)*i + (1,) + tail


def naive(y,p):
    free,B = basis(y,p,p)
    # Every projective branch complement point contributes the number of cube roots of -F.
    hist = [0]*p
    for w in range(p):
        hist[w**3%p] += 1
    counts = [0]*4
    singular = []
    for c in projective(p,4):
        x = [sum(a*b for a,b in zip(c,col))%p for col in zip(*B)]
        f = sum(u**3 for u in x)%p
        counts[hist[-f%p]] += 1
        if f == 0 and not any(sum(v*u*u for u,v in zip(x,row))%p for row in B):
            singular.append(c)
    return sum(i*n for i,n in enumerate(counts)), counts, singular


def check_control(P,Q,p):
    S,D,M,y = data(P,Q)
    [i] = [i for i,v in enumerate(M) if v%p==0]
    assert S*D%p and gcd(*[abs(v) for v in M]) == 1
    valuation = ordp(M[i],p)
    prec = 2*valuation+3
    mod = p**prec
    free,B = basis(y,p,mod)
    count,hist,[node] = naive(y,p)
    assert node[0] == 1
    c = list(node)
    # Lift the critical point, independently of the valuation formula for the cell.
    for _ in range(prec):
        f,grad,H = evaluate(B,c,mod)
        H = [r[1:] for r in H[1:]]
        den = pow(det(H),-1,mod)
        for j in range(3):
            Hj = [r[:] for r in H]
            for k in range(3):
                Hj[k][j] = grad[k+1]
            c[j+1] = (c[j+1]-den*det(Hj))%mod
    f,grad,H = evaluate(B,c,mod)
    assert all(v==0 for v in grad[1:])
    n = ordp(f,p)
    assert n == 2*valuation
    Qmat = [[v*pow(2,-1,p)%p for v in row[1:]] for row in H[1:]]
    d = -det(Qmat)%p  # Q ~ xy + d z^2 up to squares in d.
    u = f//p**n%p
    # Integral minimal local elliptic curve in short form: z² = (-1/d)(w³+p^(n mod 6)*u).
    # The 2-division roots w³=-p^r*u visibly distinguish tame cubic inertia.
    inertia = 6//gcd(6,n)
    e2 = 3//gcd(3,n)
    corr = 0
    if n%6==0:
        N = 1+sum((d*z*z+w**3+u)%p==0 for w,z in product(range(p),repeat=2))
        corr = p*(p+1-N)
    raw = 1+p+p*p+p**3-count
    print('cell',divmod(i,3),'m',M[i],'root',zcube(M[i]),'p',p,'v(m)',valuation,
          'naive#',count,'fibres 0/1/2/3',hist,'node',node,'Hessian d',d,'v(f*)',n,
          'unit',u,'e(2-div)',e2,'inertia',inertia,'rawH3',raw,'correction',corr,
          'traceH3 on invariants',raw+corr)


def cusp_example():
    p=11; P=(p**6,1,6); Q=(0,2,3)
    S,D,M,y=data(P,Q)
    assert ordp(D,p)==6 and S%p and all(v%p or ordp(v,p)%3==0 for v in M)
    _,_,[node] = naive(y,p)
    _,B=basis(y,p,p)
    _,_,H=evaluate(B,node,p)
    H=[r[1:] for r in H[1:]]
    radical=[v for v in projective(p,3) if all(sum(a*b for a,b in zip(v,r))%p==0 for r in H)]
    [v]=radical
    cubic=evaluate(B,[0,*v],p)[0]
    assert cubic
    print('cusp example v11(D)',ordp(D,p),'node',node,'Hessian radical',v,'cubic',cubic)


if __name__ == '__main__':
    for k,(P,Q) in enumerate(grids(SEEDS,18)):
        if k in (3,17):
            print('distinct control (zero-based)',k,P,Q)
            check_control(P,Q,19)
    cusp_example()
