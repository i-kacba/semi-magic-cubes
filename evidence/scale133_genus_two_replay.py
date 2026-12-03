"""Replay the three height branches by enumerating the original projective row.

PARI supplies candidate finite-group generators. Their generation is checked
by point arithmetic, cyclic subgroup membership and Hasse's bound. The sieve
then enumerates the cube roots directly, without inverting the elliptic map.
"""
from array import array
from itertools import chain
from math import gcd, isqrt
from pathlib import Path
import re
from cypari2 import Pari

H, K, M = 152551, 8727992, 8192
pari = Pari()


def factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def validate(p, wanted):
    assert list(factors(p)) == [p] and (6*H*K*(K-H)) % p
    k = 4*(K-H)*pow(H, -1, p) % p

    def add(P, Q):
        if P is None: return Q
        if Q is None: return P
        x, y = P
        z, t = Q
        if x == z:
            if (y+t) % p == 0: return None
            slope = (3*x*x+18*x-6*k)*pow(2*y, -1, p) % p
        else:
            slope = (t-y)*pow(z-x, -1, p) % p
        X = (slope*slope-9-x-z) % p
        return X, (slope*(x-X)-y) % p

    def mul(n, P):
        if n < 0:
            n, P = -n, (P[0], -P[1] % p)
        Q = None
        while n:
            if n & 1: Q = add(P, Q)
            P = add(P, P)
            n //= 2
        return Q

    E = pari.ellinit([0,9,0,-6*k,k*k], p)
    N, invariants, generators = pari.ellgroup(E, p, 1)
    n = int(invariants[0])
    gens = [tuple(map(int, P)) for P in generators]
    for x, y in gens:
        assert (y*y-x**3-(3*x-k)**2) % p == 0
    G = gens[0]
    assert mul(n, G) is None and all(mul(n//q,G) is not None for q in factors(n))
    if len(gens) == 2:
        r = int(invariants[1])
        step = isqrt(n)+1
        table = set()
        P = None
        for _ in range(step):
            table.add(P)
            P = add(P, G)
        jump = mul(-step,G)

        def in_first(P):
            for _ in range(step+1):
                if P in table: return True
                P = add(P,jump)
            return False

        assert in_first(mul(r,gens[1]))
        assert all(not in_first(mul(r//q,gens[1])) for q in factors(r))
    else:
        assert len(gens) == 1
        r = 1
    # The generated subgroup has order n*r. Hasse rules out any larger multiple.
    assert n*r == int(N) and 2*n*r > p+1+isqrt(4*p)
    sub = {None}
    for G in gens:
        step = mul(M,G)
        P = step
        previous = sub.copy()
        while P not in previous:
            sub.update(add(P,Q) for Q in previous)
            P = add(P,step)
    assert len(sub) == n*r//(gcd(n,M)*gcd(r,M))

    roots = array('i', [-1])*p
    taus = []
    for x in range(p):
        c = x*x % p*x % p
        roots[c] = x
        if c == H % p: taus.append(x)
    assert len(taus) == 3
    zeta = taus[1]*pow(taus[0],-1,p) % p
    assert zeta != 1 and pow(zeta,3,p) == 1

    def image(u,y,t):
        if (u+t) % p == 0: return None
        f = pow(u+t,-1,p)
        return k*t*u*f*f % p, k*y*pow(f,3,p) % p

    targets = []
    for tau in taus:
        reps = [None]
        for a,b,c,w in ((24,55,206,1),(115,178,619,3)):
            if c*w % p == 0: reps.append(None)
            else:
                u = a*b*pow(c*w,-1,p) % p
                y = (2*pow(a*pow(w,-1,p),3,p)+H-u**3) % p
                reps.append(image(u,y,tau))
        targets.append([{add(reps[i],g) for g in sub} for i in range(3)])

    null = [i for i in wanted if all(None in sets[i] for sets in targets)]
    starts = {i:({None} if i in null else set()) for i in wanted}
    abscissae = {i:set() for i in wanted}
    first = set(chain.from_iterable(targets[0][i] for i in wanted))
    for s,x in enumerate(roots):
        if x < 0: continue
        y,z = roots[(s+H)%p],roots[(s+K)%p]
        if y < 0 or z < 0: continue
        if z == 0:
            for i in null:
                starts[i].add(s)
                abscissae[i].add(None)
            continue
        u = x*y*pow(z,-1,p) % p
        h = (2*s+H-pow(u,3,p)) % p
        for _ in range(3 if u else 1):
            P = image(u,h,taus[0])
            if P in first:
                points = [P] + [image(u,h,t) for t in taus[1:]]
                for i in wanted:
                    if all(Q in sets[i] for Q,sets in zip(points,targets)):
                        starts[i].add(s)
                        abscissae[i].add(u)
            u = u*zeta % p
    expected = [None,24**3 % p,115**3*pow(27,-1,p) % p]
    assert all(starts[i] == {expected[i]} for i in wanted), (p,starts)
    ab = [None,660*pow(103,-1,p) % p,20470*pow(1857,-1,p) % p]
    return [i for i in wanted if i and abscissae[i] == {ab[i]}]


if __name__ == '__main__':
    text = Path(__file__).with_name('Scale133GenusTwoHeight.lean').read_text()
    names = ('infinityModulus','firstModulus','secondModulus')
    lists = []
    for name in names:
        values = re.search(r'def '+name+r' : ℕ :=\s*\(\[([\d,\s]+)\]',text).group(1)
        ps = [int(x) for x in values.split(',')]
        assert ps == sorted(set(ps))
        lists.append(ps)
    all_primes = sorted(set(chain.from_iterable(lists)))
    abscissa_primes = {1:[],2:[]}
    for p in all_primes:
        for i in validate(p,[i for i,ps in enumerate(lists) if p in ps]):
            abscissa_primes[i].append(p)
    print('Direct projective row and certified finite group at',len(all_primes),'good primes.')
    print('All exact branch products verified, counts:',list(map(len,lists)))
    for i,ps in abscissa_primes.items():
        print('unique abscissa',i,len(ps),ps)
