"""Independent PARI verification using the H1 sextic and the inverse elliptic map.

For small primes enumerate the sextic, and for a specified Mordell-Weil
coset invert the elliptic map on a coset of mE(F_p). Both routines retain the
common recovered base in the three degree-one embeddings. m is a power of 2.
"""
from functools import lru_cache
from itertools import product
from math import gcd
from cypari2 import Pari
from independence import P as H,Q as K

pari=Pari()
SMALL=(103,197,401,409,439,571,1213,1321,1741)
LARGE=(1213,3517,15919,16927,19531,23593,28669,38791,38821,41149,
       47059,48541,48817,49297,57301,63421,67891)


class Place:
    def __init__(self,p,m):
        assert pari.isprime(p) and (6*H*K*(K-H))%p and m>0 and m & (m-1)==0
        self.p=p
        self.m=m
        self.k=4*(K-H)*pow(H,-1,p)%p
        self.E=pari.ellinit([0,9,0,-6*self.k,self.k**2],p)
        self.taus=tuple(int(a) for a in pari.polrootsmod(pari('x')**3-H,p))
        assert self.taus
        N,inv,basis=pari.ellgroup(self.E,p,1)
        self.N=int(N)
        self.sub={None}
        expected=1
        for n,G in zip(inv,basis):
            expected*=int(n)//gcd(int(n),m)
            step=self.to_tuple(pari.ellmul(self.E,G,m))
            orbit=[None]
            point=step
            while point is not None:
                orbit.append(point)
                point=self.add(point,step)
            self.sub={self.add(a,b) for a in self.sub for b in orbit}
        assert len(self.sub)==expected
        self.ids={}
        self.zero=self.coset(None)
        self.generators=[]
        for tau in self.taus:
            pair=[]
            for a,b,c,w in ((24,55,206,1),(115,178,619,3)):
                if (c*w)%p==0:
                    g=None
                else:
                    u=a*b*pow(c*w,-1,p)%p
                    y=(2*pow(a*pow(w,-1,p),3,p)+H-u**3)%p
                    g=self.image(u,y,tau)
                pair.append(g)
            self.generators.append(pair)

    @staticmethod
    def to_tuple(R):
        return None if len(R)==1 else tuple(int(a) for a in R)

    @staticmethod
    def as_point(R):
        return [0] if R is None else list(R)

    def add(self,P,Q):
        if P is None: return Q
        if Q is None: return P
        return self.to_tuple(pari.elladd(self.E,list(P),list(Q)))

    @lru_cache(maxsize=16384)
    def mul(self,n,P):
        return self.to_tuple(pari.ellmul(self.E,self.as_point(P),n))

    def coset(self,P):
        if P not in self.ids:
            tag=len(self.ids)
            for s in self.sub: self.ids[self.add(P,s)]=tag
        return self.ids[P]

    def image(self,u,y,tau):
        p=self.p
        if (u+tau)%p==0: return None
        P=(self.k*tau*u*pow(u+tau,-2,p)%p,self.k*y*pow(u+tau,-3,p)%p)
        assert pari.ellisoncurve(self.E,list(P))
        return P

    def roots(self,n):
        n%=self.p
        if not n:return (0,)
        if pari.kronecker(n,self.p)!=1:return ()
        s=int(pari.sqrt(pari.Mod(n,self.p)))
        return (s,self.p-s)

    def classes(self,m,n):
        return [self.add(self.mul(m,A),self.mul(n,B)) for A,B in self.generators]

    def values(self,u):
        return self.roots(u**6+(4*K-2*H)*u**3+H**2)

    def start(self,u,y):
        return (y+u**3-H)*pow(2,-1,self.p)%self.p

    def lifts(self,s):
        p=self.p
        return all(not a%p or pow(a,(p-1)//gcd(3,p-1),p)==1 for a in (s,s+H,s+K))

    def sieve(self,candidates):
        """Forward enumeration of the quotient at every finite u plus infinity."""
        p=self.p
        ok={(self.zero,)*len(self.taus)}
        for u in range(p):
            for y in self.values(u):
                if self.lifts(self.start(u,y)):
                    ok.add(tuple(self.coset(self.image(u,y,t)) for t in self.taus))
        return {(m,n) for m,n in candidates if tuple(map(self.coset,self.classes(m,n))) in ok}

    def bases(self,m,n,marked=False):
        """Enumerate all locally liftable starts in this coset by the inverse map."""
        p=self.p
        t=self.taus[0]
        rep=self.classes(m,n)
        tags=tuple(map(self.coset,rep))
        out=set()
        if all(z==self.zero for z in tags):
            out.add(None)  # W=0, both sextic infinities map to odd torsion
            if self.lifts(-K):out.add(((-K)%p,None) if marked else (-K)%p)  # Z=0, still finite row start
        for T in self.sub:
            point=self.add(rep[0],T)
            if point is None:
                candidates=[((-t)%p,y) for y in self.values(-t)]
            elif point[0]==0:
                candidates=[(0,y) for y in self.values(0)]
            else:
                x,ey=point
                candidates=[]
                for root in self.roots(self.k*(self.k-4*x)):
                    u=t*(self.k-2*x+root)*pow(2*x,-1,p)%p
                    y=ey*pow(u+t,3,p)*pow(self.k,-1,p)%p
                    assert (y*y-u**6-(4*K-2*H)*u**3-H**2)%p==0
                    candidates.append((u,y))
            for u,y in candidates:
                s=self.start(u,y)
                if self.lifts(s) and tuple(self.coset(self.image(u,y,z)) for z in self.taus)==tags:
                    out.add((s,u) if marked else s)
        return out

    def finish(self):
        self.mul.cache_clear()


def verify():
    keep=set(product(range(64),repeat=2))
    for p in SMALL:
        place=Place(p,64)
        keep=place.sieve(keep)
        print('mod 64',p,len(keep),flush=True)
        place.finish()
    expected={(0,0),(1,0),(0,1)}
    assert keep==expected
    for m in (128,256,512,1024,2048,4096,8192,16384):
        keep={(a+i*(m//2),b+j*(m//2)) for a,b in keep for i,j in product(range(2),repeat=2)}
        for p in LARGE:
            place=Place(p,m)
            keep={(i,j) for i,j in keep if place.bases(i,j)}
            place.finish()
            if keep==expected:break
        print('mod',m,'survivors',len(keep),sorted(keep) if len(keep)<=24 else '',flush=True)
    return keep


if __name__=='__main__':
    print('PARI',pari.version(),flush=True)
    verify()
