"""Forced good primes in each of the three surviving E(K1)/8192 classes."""
from fractions import Fraction
from math import gcd, prod
from scale133_genus_two_verify import H,K,pari,Place

M=8192
BRANCHES=((0,0),(1,0),(0,1))
A=24**3
B=Fraction(115**3,27)

def candidates(limit):
    for pp in pari.primes([5,limit]):
        p=int(pp)
        if p%3!=1 or (6*H*K*(K-H))%p==0 or pow(H,(p-1)//3,p)!=1:
            continue
        k=4*(K-H)*pow(H,-1,p)%p
        E=pari.ellinit([0,9,0,-6*k,k*k],p)
        n=int(pari.ellcard(E))
        # Skip primes with a small quotient. Omitting a prime weakens the bound.
        part=n & -n
        if part<16 or part*part*12<p:continue
        inv=list(map(int,pari.ellgroup(E)))
        size=prod(gcd(t,M) for t in inv)
        if size*size*12>=p and (p<=100000 or n//size<=900):yield p


def certify(primes):
    hits={c:[] for c in BRANCHES}
    for p in primes:
        C=Place(p,M)
        for coeff,expected in zip(BRANCHES,(None,A%p,(B.numerator*pow(B.denominator,-1,p))%p)):
            ab = (None,660*pow(103,-1,p)%p if p!=103 else None,
                  20470*pow(1857,-1,p)%p if 1857%p else None)[BRANCHES.index(coeff)]
            mark = (expected,ab) if expected is not None else None
            bases=C.bases(*coeff,marked=True)
            assert mark in bases
            if bases=={mark}:
                hits[coeff].append(p)
        C.finish()
    N0,N1,N2=[prod(hits[x]) for x in BRANCHES]
    # If w>0 is a primitive root denominator, a^2 <= H w^3.
    # An unrecognized row in a known-point branch has
    # product^2 <= D^2 H^3 w^9, D=1 or 27, since 24^2 and (115/3)^2 are <=H.
    power=0
    while all((N0>10**(power+1), N1**2>H**3*10**(9*(power+1)),
               N2**2>27**2*H**3*10**(9*(power+1)))):power+=1
    for branch in BRANCHES:print(branch,len(hits[branch]),hits[branch],flush=True)
    print('Any third primitive root denominator w exceeds 10^',power,sep='')
    c_bound = 32*H*K*(K-H)
    limits = []
    for N,U in ((N1,660),(N2,20470)):
        l = 0
        while N**5 > U**5*c_bound**2*10**(12*(l+1)): l+=1
        limits.append(l)
    print('Branch lower powers from the locked abscissa:',len(str(N0))-1,*limits)
    print('Any third primitive root denominator w exceeds 10^',min(len(str(N0))-1,*limits),sep='')
    return hits,power

if __name__=='__main__':
    import sys
    certify(candidates(int(sys.argv[1]) if len(sys.argv)>1 else 60000))
