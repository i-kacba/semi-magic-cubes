"""Exact controls for the bracket map, the inverse lift and the real twist."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt, prod
from pathlib import Path
import random
import sys

class Quad:
    """An element of a relative quadratic algebra with generator squared d."""
    def __init__(self, a, b, d):
        self.a, self.b, self.d = a, b, d

    def parts(self, other):
        if isinstance(other, Quad) and other.d == self.d:
            return other.a, other.b
        return other, 0

    def __add__(self, other):
        a,b = self.parts(other)
        return Quad(self.a+a,self.b+b,self.d)

    __radd__ = __add__

    def __neg__(self):
        return Quad(-self.a,-self.b,self.d)

    def __sub__(self, other):
        a,b = self.parts(other)
        return Quad(self.a-a,self.b-b,self.d)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        a,b = self.parts(other)
        return Quad(self.a*a+self.d*(self.b*b),self.a*b+self.b*a,self.d)

    __rmul__ = __mul__

    def inv(self):
        inv_norm = 1/(self.a*self.a-self.d*(self.b*self.b))
        return Quad(self.a*inv_norm,-self.b*inv_norm,self.d)

    def __truediv__(self, other):
        if isinstance(other, Quad) and other.d == self.d:
            return self*other.inv()
        return Quad(self.a/other,self.b/other,self.d)

    def __rtruediv__(self, other):
        return self.inv()*other

    def __eq__(self, other):
        return (self.a,self.b)==self.parts(other)

    def __repr__(self):
        return f"({self.a} + {self.b} sqrt({self.d}))"

    def conj(self):
        return Quad(self.a,-self.b,self.d)

EVEN = [(0,1,2),(1,2,0),(2,0,1)]
ODD = [(0,2,1),(1,0,2),(2,1,0)]
AXES = [tuple(Q(i==j) for i in range(3)) for j in range(3)]
FRAME = AXES+[(Q(1),)*3]
ALPHA = (0,1,4)
DELTA = (2,3,4)
TRIPLES = list(combinations(range(6),3))

def sign(p):
    return (-1)**sum(a>b for a,b in combinations(p,2))

def det(cols):
    return sum(sign(p)*prod(cols[j][p[j]] for j in range(3)) for p in EVEN+ODD)

def cof(V):
    return [[(-1)**(i+j)*(V[r[0]][s[0]]*V[r[1]][s[1]]-V[r[0]][s[1]]*V[r[1]][s[0]])
             for j in range(3) for s in [[c for c in range(3) if c!=j]]]
             for i in range(3) for r in [[k for k in range(3) if k!=i]]]

def grid_data(P,R):
    S = sum(P)-sum(R)
    E = sum(a*b for a,b in combinations(P,2))-sum(a*b for a,b in combinations(R,2))
    F = prod(P)-prod(R)
    return S,E,F,E*E-4*S*F

def matrix(P,R):
    A = [[None]*3 for _ in range(3)]
    P = [P[1],P[0],P[2]]
    for i,j in product(range(3),repeat=2):
        r = next(r for r in range(3) if EVEN[i][r]==ODD[j][r])
        A[r][EVEN[i][r]] = P[i]-R[j]
    return A

def lift(P,R,d=None):
    S,E,F,D = grid_data(P,R)
    assert S != 0 and D != 0
    if d is None:
        if isinstance(D,Q) and D>=0 and isqrt(D.numerator)**2==D.numerator and isqrt(D.denominator)**2==D.denominator:
            d = Q(isqrt(D.numerator),isqrt(D.denominator))
        else:
            d = Quad(S*0,S*0+1,D)
    rho = (d+E)/(2*S)
    a = [rho*0+P[i]-rho for i in (1,0,2)]
    b = [rho-q for q in R]
    assert all(t != 0 for t in a+b) and prod(a)==-prod(b)
    t = b[2]*b[1]/a[0]
    V = [[t*0+1,t*0+1,t*0+1],
         [t*0+1,-b[2]/t,a[1]/t],
         [t*0+1,a[2]/t,-b[1]/t]]
    assert [[t*v*c for v,c in zip(x,y)] for x,y in zip(V,cof(V))]==matrix(P,R)
    return AXES + list(zip(*V))

def bracket(points, T):
    return det([points[i] for i in T])

def comp(T):
    return tuple(i for i in range(6) if i not in T)

def trope(points,T):
    U = comp(T)
    return sign(T+U)*bracket(points,T)*bracket(points,U)

def tropes(points):
    return [trope(points,T) for T in TRIPLES if 0 in T]

def same_projective(a,b):
    i = next(i for i,v in enumerate(a) if v != 0)
    return b[i]!=0 and all(x*b[i]==y*a[i] for x,y in zip(a,b))

def transform(points,I):
    """Quadratic plane Cremona map centered at the indicated three labels."""
    centers = [points[i] for i in I]
    new = []
    for i,p in enumerate(points):
        if i in I:
            new.append(AXES[I.index(i)])
            continue
        coords = [det(centers[:j]+[p]+centers[j+1:]) for j in range(3)]
        new.append(tuple(prod(c for k,c in enumerate(coords) if k!=j) for j in range(3)))
    return new

def frame(points):
    first = points[:3]
    coords = [det(first[:j]+[points[3]]+first[j+1:]) for j in range(3)]
    result = []
    for p in points:
        q = [det(first[:j]+[p]+first[j+1:])/coords[j] for j in range(3)]
        t = next(v for v in q if v!=0)
        result.append(tuple(v/t for v in q))
    return result

def conj(t):
    return t.conj() if isinstance(t,Quad) else t

def alternative(P,R,d=None):
    pts = lift(P,R,d)
    pts1 = frame(transform(transform(pts,ALPHA),DELTA))
    assert same_projective(tropes(pts),tropes(transform(transform(pts1,DELTA),ALPHA)))
    return pts,pts1

def cbrt(n):
    n = abs(n)
    a,b = 0,n+1
    while b-a>1:
        m = (a+b)//2
        if m**3 <= n:
            a = m
        else:
            b = m
    return a**3 == n

def check(P,R):
    S,E,F,D=grid_data(P,R)
    pts,pnew=alternative(P,R)
    A=matrix(P,R)
    x,y,z = [A[0][j]*A[1][j] for j in range(3)]
    assert (x+y-z)*(x+y-z)-4*x*y==D
    W = list(zip(*pts[3:]))
    if isinstance(W[1][1],Quad):
        C = cof(W)
        gal = [tuple(c/next(k for k in row if k!=0) for c in row) for row in C]
        vp = [tuple(conj(c) for c in row) for row in W]
        assert frame(AXES+list(zip(*gal)))==frame(AXES+list(zip(*vp)))
        assert all(conj(z)==zb for z,zb in zip(pnew[4],pnew[5]))
    s = sum(P)
    y = [p-(2*s-sum(R))/3 for p in P]+[r+(s-2*sum(R))/3 for r in R]
    assert sum(y)==0
    assert sum(t*t*t*t for t in y)-(sum(t*t for t in y)*sum(t*t for t in y))/4==D
    h = [y[i]+y[i+3] for i in range(3)]
    k = [y[i]-y[i+3] for i in range(3)]
    a = (h[0]-h[2])*(h[0]-h[2])-k[1]*k[1]
    b = (h[1]-h[2])*(h[1]-h[2])-k[0]*k[0]
    e = 2*(h[0]-h[2])*(h[1]-h[2])+k[2]*k[2]-k[0]*k[0]-k[1]*k[1]
    assert e*e-4*a*b==16*D
    return D

if __name__=="__main__":
    rng=random.Random(926)
    count=0
    for _ in range(100):
        P,R = [[Q(rng.randrange(-40,40),rng.randrange(1,6)) for _ in range(3)] for _ in range(2)]
        if len(set(P+R))==6 and grid_data(P,R)[0]*grid_data(P,R)[3]!=0:
            check(P,R)
            count+=1
    print("Random rational checks:",count)
    P = list(map(Q,(0,1147627,307173627)))
    R = list(map(Q,(-373248,-4492125,-236029032)))
    cells=[p-r for p in P for r in R]
    assert [int(m) for m in cells if not cbrt(int(m))]==[543202659]
    print("Cubic-field control D:",check(P,R))
    w = Quad(Q(-1,2),Q(1,2),Q(-3))
    P = [w*0,w*(-216)+297,w*216+513]
    R = [w*0+1000,w*168+489,w*(-168)+321]
    print("Eisenstein control D:",check(P,R))
    if len(sys.argv)>1:
        sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"foundations"))
        from check import grids
        counter=0
        for P,R in grids(Path(sys.argv[1]),400):
            check(list(map(Q,P)),list(map(Q,R)))
            counter += 1
        assert counter==400
        print("Eight-cube rational controls:",counter)
