"""Certify rank-one classes or a file of primitive directions with a two-prime sieve."""
import argparse
import csv
from fractions import Fraction
from functools import cache
from pathlib import Path
import subprocess
import sys
from common import HERE, HEIGHT_SUM, MIN_HEIGHT, add, field, height_interval, index_cap, mul, neg, parse_gp, prime, reduce_point
import census

COLUMNS = 'stage d vector Gx Gy torsion saturation_index_upper height_lo height_hi index_cap p q triples_mod_p triples_mod_p_and_q exact_trace_triples physical_survivors residuals'.split()
census.prime = cache(prime)


def saturation(path):
    for line in Path(path).read_text().splitlines():
        d, bound, basis, torsion = map(parse_gp,line.split('\t'))
        yield d, bound, [tuple(map(Fraction,p)) for p in basis], [None if p==[0] else tuple(map(Fraction,p)) for p in torsion]


def jobs(saturated, directions):
    if directions is None:
        for d, bound, basis, torsion in sorted(saturation(saturated)):
            assert len(basis)==1
            yield d, bound, (1,), basis[0], torsion, height_interval(16*d, basis[0])
        return
    bases = {d:(bound,basis,torsion) for d,bound,basis,torsion in saturation(saturated)}
    with Path(directions).open() as source:
        for row in csv.DictReader(source):
            d = int(row['d'])
            vector = tuple(map(int,row['vector'].split()))
            bound,basis,torsion = bases[d]
            point = None
            for p,n in zip(basis,vector,strict=True):
                part = mul(p,abs(n))
                point = add(point, part if n>=0 else neg(part))
            assert point is not None
            yield d,bound,vector,point,torsion,(Fraction(row['height_lo']),Fraction(row['height_hi']))


def witness(g, k, torsion, indices, primes):
    # A small number of extra reductions remove incidental two-prime collisions
    # before exact rational arithmetic, while preserving the original counts.
    for p in primes:
        gbar = reduce_point(g,p)
        reduced = []
        for n,t in indices:
            point = mul(gbar,abs(n),p)
            reduced.append(add(point if n>0 else neg(point,p),reduce_point(torsion[t],p),p))
        if all(P is not None for P in reduced):
            y,z,w = (P[1] for P in reduced)
            if (y*z+y*w+z*w+k)%p:
                return 'modular'
    exact = []
    for n,t in indices:
        point = mul(g,abs(n))
        exact.append(add(point if n>0 else neg(point),torsion[t]))
    y,z,w = (P[1] for P in exact)
    if y*z+y*w+z*w != -k:
        return 'not exact'
    xs = {p[0] for p in exact}
    return 'positive scalene' if len(xs)==3 and min(xs)>0 else 'nonphysical'


def sieve(child, g, k, torsion, N, low):
    indices = [(n,t) for n in range(-N,N+1) if n for t in range(len(torsion))]
    p,values = field(g,k,torsion,indices,10**9)
    q,other = field(g,k,torsion,indices,p+10**5)
    assert p!=q
    child.stdin.write(f'{p} {q} {len(indices)}\n')
    child.stdin.write(''.join(f'{v} {w}\n' for v,w in zip(values,other,strict=True)))
    child.stdin.flush()
    first,*hits = map(int,child.stdout.readline().split())
    assert len(hits)%3==0
    exact, physical, residuals = 0,0,[]
    for a,b,c in zip(hits[::3],hits[1::3],hits[2::3]):
        assert a<b<c and values[a]*values[b]*values[c]%p==other[a]*other[b]*other[c]%q==1
        triple = (indices[a],indices[b],indices[c])
        small_primes = (l for l in range(100003,100151,2) if k%l and census.prime(l))
        result = witness(g,k,torsion,triple,small_primes)
        exact += result in ('nonphysical','positive scalene')
        physical += result=='positive scalene' and sum(n*n for n,t in triple)*max(low,MIN_HEIGHT)<HEIGHT_SUM
        residuals.append(f'{triple} {result}')
    return p,q,first,len(hits)//3,exact,physical,' | '.join(residuals)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('saturated')
    parser.add_argument('--directions')
    parser.add_argument('--min',type=int,default=-10**9)
    parser.add_argument('--max',type=int,default=10**9)
    args = parser.parse_args()
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(COLUMNS)
    with subprocess.Popen([str(HERE/'sieve')],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as child:
        for d,bound,v,g,torsion,(low,high) in jobs(args.saturated,args.directions):
            if not args.min<=d<=args.max:
                continue
            assert g[1]**2==g[0]**3+16*d
            N = index_cap(low)
            stage = 'cyclic' if args.directions else 'rank1'
            writer.writerow([stage,d,' '.join(map(str,v)),*g,len(torsion),bound,low,high,N,
                             *sieve(child,g,16*d,torsion,N,low)])
            sys.stdout.flush()
        child.stdin.close()
        assert child.wait()==0


if __name__ == '__main__':
    main()
