"""Recompute the finite Mordell-Weil sieve, with the exact survivor formula as the oracle."""
from os import environ
from itertools import permutations, product, chain
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

DIR=Path(__file__).resolve().parent
primes={
 68:{
  12:[5,11,23,47,59,73,179,191,241,349,373,769,919],
  36:[19,53,71,89,107,251,307,359],
  72:[23,47,73,241,2473]},
 181:{
  12:[5,11,13,17,23,37,47,59,71,179,193],
  36:[53,71,107,251,269,359,523,757,1439,1801,2251,3907],
  72:[23,47,193,479,2591,5113]},
 199:{
  12:[5,7,11,13,19,23,53,59,71,107,109,167,181,191,307,433],
  36:[17,53,71,89,107,179,307,433],
  72:[23,47,71,191,409,1297]}}
def classes(d,m,off):
    buckets=[[]for _ in range(3)]
    for i,j in product(range(m),repeat=2):
        if d==68:
            if (i+j-off)%3:continue
            r=i%3
        else:r=(i-j)%3
        buckets[r].append(i*m+j)
    return buckets
def filter_local(R,t,idx,S):
    if t<=105:
        mask=bytearray(t**3)
        for key in S:
            u,sub=divmod(key,t*t);v,w=divmod(sub,t)
            for x,y,z in permutations((u,v,w)):mask[(x*t+y)*t+z]=1
        return [r for r in R if mask[(idx[r[0]]*t+idx[r[1]])*t+idx[r[2]]]]
    def enc(r):
        a,b,c=sorted(idx[x] for x in r)
        return (a*t+b)*t+c
    return [r for r in R if enc(r) in S]
def lift_packets(previous,old,m):
    def lift(a):
        i,j=divmod(a,old)
        return [x*m+y for x in range(i,m,old) for y in range(j,m,old)]
    return chain.from_iterable(product(*map(lift,r)) for r in previous)
def negative(r,m):
    i,j=divmod(r,m)
    return (-i%m)*m+(-j%m)
def certify(exe,d,off):
    prev=None;old=0
    for m,pp in primes[d].items():
        R=(product(*classes(d,m,off)) if prev is None else lift_packets(prev,old,m))
        result=run([exe,str(d),str(m)],input=' '.join(map(str,pp)),capture_output=True,check=True,text=True)
        lines=iter(result.stdout.splitlines());counts=[]
        for expected in pp:
            p,t,h,j,n=map(int,next(lines).split());assert p==expected and h==t*j
            idx=list(map(int,next(lines).split()))
            S=set(map(int,next(lines).split()));assert len(S)==n and len(idx)==m*m
            R=filter_local(R,t,idx,S);counts.append((p,len(R)))
        assert next(lines,None) is None
        print(d,off,m,counts)
        prev,old=R,m
    if off:
        want={(m-2,(m-2)*m,m*m-1)}
    else:
        want={(0,t,negative(t,m)) for t in classes(d,m,0)[1]}
    assert set(prev)==want and len(prev)==len(want)
    print('complete packet and nine-cell profiles',d,off,len(want))
with TemporaryDirectory(dir=DIR) as tmp:
    exe=Path(tmp)/'local'
    run(['c++','-std=c++17','-O2','-Wall','-Wextra',str(DIR/'local.cpp'),'-o',exe],check=True,env={**environ,'TMPDIR':tmp})
    for d in primes:
        for off in (range(2) if d==68 else (0,)):certify(exe,d,off)
