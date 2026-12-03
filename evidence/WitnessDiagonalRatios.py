#!/usr/bin/env python3
"""Move both reflected secants on six new diagonal-sum conics."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd

from WitnessCubeClassJoin import cube_root
from WitnessDiagonalCover import MODULI
from WitnessFixedStepTriples import primitive
from WitnessGapJoin import square
from WitnessRationalSupport import witness


HEIGHT = 32
SEEDS = (
    (2,9,15,16), (9,16,33,34), (17,54,225,226),
    (24,55,225,226), (3,22,59,60), (23,60,95,102),
)
CUBES = {p:{a**3%p for a in range(p)} for p in (*MODULI,223,229,241,271)}


def chart(seed, m, n):
    a,y,u,v = seed
    A,B = a+v,y+u
    K = B**3-A**3
    t0,b0 = v-a,u-y
    H = B*m*m-A*n*n
    J = 2*(A*t0*n-B*b0*m)
    T,U = t0*H+n*J,b0*H+m*J
    X = A*H-T
    R,C = (3*A*A*B*T+sign*(2*B**3+A**3)*U for sign in (-1,1))
    S,E = ((2*A**3+B**3)*T+sign*3*A*B*B*U for sign in (-1,1))
    roots = (K*X,K*(B*H-U),K*(B*H+U),K*(A*H+T),R,S,C,E)
    return roots,2*K*H,R**3+C**3-(K*X)**3


def inspect(seed, m, n):
    roots,D,N = chart(seed,m,n)
    if not D:
        return "pole",None
    if any(a*D<=0 for a in roots) or N*D<=0:
        return "nonpositive",None
    if len(set(roots))!=8 or N in {a**3 for a in roots}:
        return "repeated",None
    x,y,u,v,r,s,c,e = (Q(a,D) for a in roots)
    W = Q(N,D**3)
    assert x**3+v**3==y**3+u**3
    assert s**3-r**3==y**3-x**3
    assert e**3-c**3==u**3-x**3
    cells = square(((x**3,y**3,c**3),(u**3,v**3,e**3),(r**3,s**3,W)))
    sums = {sum(line) for line in (*cells,*zip(*cells))}
    assert len(sums)==1
    z = cube_root(W)
    if z is not None:
        witness(square(((x,y,c),(u,v,e),(r,s,z))))
    return "positive_eight",dict(slope=[m,n],roots=list(map(str,(x,y,u,v,r,s,c,e))),
                                ninth=str(W),common_sum=str(sums.pop()),
                                least_primitive=min(primitive((x,y,u,v,r,s,c,e))))


def search(seed):
    a,y,u,v = seed
    assert a**3+v**3==y**3+u**3
    stats = Counter()
    exact = []
    ratios = (a+v,y+u)
    params = [(1,0)] + [(m,n) for n in range(1,HEIGHT+1) for m in range(-HEIGHT,HEIGHT+1)
                       if gcd(m,n)==1]
    for m,n in params:
        roots,D,N = chart(seed,m,n)
        stats["parameters"] += 1
        if not D:
            stats["poles"] += 1
            continue
        if (all(a*D>0 for a in roots) and N*D>0
                and len(set(roots))==8 and N not in {a**3 for a in roots}):
            stats["positive_distinct_shapes"] += 1
        if all(N%p in CUBES[p] for p in MODULI):
            z = cube_root(Q(N))
            exact.append(dict(slope=[m,n],integer_root=None if z is None else str(z),
                              status=inspect(seed,m,n)[0]))
    print(json.dumps(dict(seed=seed,sums=ratios,height=HEIGHT,counts=stats,local_pass=exact)),flush=True)


def three_adic_cube(N):
    if not N:
        return False
    v = 0
    while N%3==0:
        v += 1
        N //= 3
    return v%3==0 and N%9 in (1,8)


def crt(a, M, r, p):
    return a + M*((r-a)*pow(M,-1,p)%p),M*p


def crt_control():
    seed = SEEDS[-1]
    target = Q(395,217)
    # Find a robust 3-adic class. The unit test needs two digits past the valuation.
    k = 6
    q = 3**k
    r = next((r for r in range(q) if (N:=chart(seed,r,1)[2])%q
              and (N*3)%q and three_adic_cube(N)),None)
    if r is None:
        print(json.dumps(dict(crt="no_3_adic_class")),flush=True)
        return
    a,M = r,q
    classes = [[q,r]]
    for p in MODULI[1:]:
        r = next((r for r in range(p) if (model:=chart(seed,r,1))[1]%p
                  and model[2]%p in (CUBES[p]-{0})),None)
        if r is None:
            print(json.dumps(dict(crt="no_unit_class",modulus=p)),flush=True)
            return
        a,M = crt(a,M,r,p)
        classes.append([p,r])
    # Check the nine-root condition on the simultaneous classes before prescribing
    # a new obstruction. Then retain one control that fails at a named fresh prime.
    free = []
    for k,i in product((8,16,32,64),range(-2,3)):
        n = 1+k*M
        m = a+M*(round((target*n-a)/M)+i)
        status,_ = inspect(seed,m,n)
        free.append([m,n,status])
    print(json.dumps(dict(crt="free",representative=a,modulus=M,trial_parameters=free)),flush=True)
    for p in (223,229,241,271):
        r = next((r for r in range(p) if (model:=chart(seed,r,1))[1]%p
                  and model[2]%p not in CUBES[p]),None)
        if r is None:
            continue
        a1,M1 = crt(a,M,r,p)
        for k,i in product((8,16,32,64),range(-2,3)):
            n = 1+k*M1
            m = a1+M1*(round((target*n-a1)/M1)+i)
            if gcd(m,n)!=1:
                continue
            status,control = inspect(seed,m,n)
            if status!="positive_eight":
                continue
            roots,D,N = chart(seed,m,n)
            assert three_adic_cube(N)
            assert all(D%p and N%p in (CUBES[p]-{0}) for p in MODULI[1:])
            assert D%p and N%p not in CUBES[p]
            print(json.dumps(dict(crt="positive_eight",seed=seed,classes=classes,
                                  new_obstruction=p,control=control)),flush=True)
            return
    print(json.dumps(dict(crt="no_positive_control",classes=classes)),flush=True)


if __name__ == "__main__":
    for seed in SEEDS:
        search(seed)
    crt_control()
