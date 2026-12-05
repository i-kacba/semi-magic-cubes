"""Extend the square and cyclic Fermat-line exclusions to full image directions."""
import argparse
from fractions import Fraction
from itertools import product
from math import isqrt, lcm
from pathlib import Path
from common import rank_rows, rows, write_csv
from table import IMAGES, square

multiply = IMAGES['multiply']
is_cube = IMAGES['is_cube']
COLUMNS = 'd kind directions certificates zero_directions exclusion'.split()


def prime_support(n):
    primes=[]
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            primes.append(p)
            while n%p==0:
                n//=p
    if n>1:
        primes.append(n)
    return primes


def cubefree(q, support):
    q=Fraction(q)
    a,b=abs(q.numerator),q.denominator
    result=1
    for p in support:
        e=0
        while a%p==0:
            a//=p
            e+=1
        while b%p==0:
            b//=p
            e-=1
        result*=p**(e%3)
    cbrt=IMAGES['icbrt']
    assert cbrt(a)**3==a and cbrt(b)**3==b
    return result


def projective(k, points):
    candidates=[]
    if square(k):
        s=isqrt(k)
        z=Fraction(2*s)
        candidates.append(((z+1/z)/2,(z-1/z)/(2*s),1))
    candidates += [(y,1,x) for x,y in points if x]
    unit = (1,0,1)
    group=[unit]
    independent=[]
    for c in candidates:
        translate=[multiply(c,a,k) for a in group]
        if not any(is_cube(t,k) for t in translate):
            independent.append(c)
            group+=translate+[multiply(c,t,k) for t in translate]
    projective_reps=[]
    for coeffs in product(range(3),repeat=len(independent)):
        if next((i for i in coeffs if i),0)!=1:
            continue
        a=unit
        for c,i in zip(independent,coeffs,strict=True):
            for _ in range(i):
                a=multiply(c,a,k)
        projective_reps.append(a)
    return projective_reps


def requests(table, ranks):
    for row in rows(table):
        d=int(row['d'])
        if not (square(d) or square(-3*d)) or not row['a_E_lo']:
            continue
        if row['a_E_lo']!=row['a_E_hi'] or row['a_E_lo']=='0':
            continue
        if row['prepacket_status'] not in ('survives','square line field','cyclic line field'):
            continue
        k=16*d
        _,_,_,_,points,_,_=ranks[d]
        directions=projective(k,points)
        assert len(directions)==(3**int(row['a_E_lo'])-1)//2
        if square(d):
            support=prime_support(2*isqrt(k))
            entries=[]
            for a,b,n in directions:
                m=cubefree(a+b*isqrt(k),support)
                companion=cubefree(m*m,support)
                assert m>1 and companion>1
                entries.append((m,companion))
            yield d,'square',sorted(set(entries))
        else:
            entries=[]
            for a,b,n in directions:
                scale=lcm(Fraction(n).denominator,Fraction(a).denominator)
                entries.append((int(3*n*scale**2),int(2*a*scale**3)))
            yield d,'cyclic',entries


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('table')
    parser.add_argument('ranks',nargs='+')
    parser.add_argument('--results',type=Path)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    jobs=list(requests(args.table,rank_rows(args.ranks)))
    if not args.results:
        print(Path(__file__).with_name('lines.gp').read_text())
        for m in sorted({m for _,kind,es in jobs if kind=='square' for pair in es for m in pair}):
            print(f'print("square\\t{m}\\t",twistbounds({m}));')
        for d,kind,es in jobs:
            if kind=='cyclic':
                for i,(a,b) in enumerate(es):
                    print(f'print("cyclic\\t{d}:{i}\\t",cyclicsymbol(x^3-({a})*x-({b})));')
    else:
        output=[]
        lookup={}
        for line in args.results.read_text().splitlines():
            kind,key,values=line.split('\t')
            lookup[kind,key]=values
        for d,kind,es in jobs:
            if kind=='square':
                values=[f'{m}:{lookup[kind,str(m)]} {n}:{lookup[kind,str(n)]}' for m,n in es]
                zero=sum(any(lookup[kind,str(m)]=='[0, 0]' for m in pair) for pair in es)
            else:
                values=[lookup[kind,f'{d}:{i}'] for i in range(len(es))]
                zero=sum(not value.endswith(', 0]') for value in values)
            outcome=f'{kind} line field' if zero==len(es) else ''
            output.append(dict(zip(COLUMNS,(d,kind,len(es),' | '.join(values),zero,outcome))))
        write_csv(args.output,COLUMNS,output)


if __name__=='__main__':
    main()
