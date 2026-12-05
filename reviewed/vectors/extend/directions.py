"""Enumerate short primitive directions in a certified height lattice."""
import argparse
import csv
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, isqrt, lcm
from pathlib import Path
from common import DIRECTION_HEIGHT, HEIGHT_SUM, add, height_interval, integer_power_bound, mul, neg
from packets import saturation


def determinant(matrix):
    if len(matrix)==1:
        return matrix[0][0]
    return sum((-1)**i * matrix[0][i] * determinant(
        [row[:i]+row[i+1:] for row in matrix[1:]]) for i in range(len(matrix)))


def pair_interval(k, p, q):
    lo, hi = height_interval(k, add(p,q), 6)
    a,b = height_interval(k,p,6)
    c,d = height_interval(k,q,6)
    return (lo-b-d)/2, (hi-a-c)/2


def height_matrices(k,basis):
    rank = len(basis)
    middle = [[Fraction(0)]*rank for _ in basis]
    errors = [Fraction(0)]*rank
    for i,p in enumerate(basis):
        for j,q in enumerate(basis[:i+1]):
            low,high = height_interval(k,p,6) if i==j else pair_interval(k,p,q)
            middle[i][j] = middle[j][i] = (low+high)/2
            errors[i] += (high-low)/2
            if i!=j:
                errors[j] += (high-low)/2
    radius = max(errors)
    matrices = []
    for shift in (-radius, radius):
        matrix = [row.copy() for row in middle]
        for i in range(rank):
            matrix[i][i] += shift
            assert determinant([row[:i+1] for row in matrix[:i+1]])>0
        matrices.append(matrix)
    return matrices


def slices(matrix, bound):
    """Integer intervals for the final coordinate of v^t M v < bound."""
    rank = len(matrix)
    det = determinant(matrix)
    coord_caps = []
    for i in range(rank-1):
        minor = [row[:i]+row[i+1:] for j,row in enumerate(matrix) if i!=j]
        coord_caps.append(integer_power_bound(bound * determinant(minor) / det))
    denom = lcm(bound.denominator, *(x.denominator for row in matrix for x in row))
    bound = int(bound * denom)
    matrix = [[int(x * denom) for x in row] for row in matrix]
    a = matrix[-1][-1]
    for prefix in product(*(range(-n,n+1) for n in coord_caps)):
        b = 2*sum(matrix[-1][i]*x for i,x in enumerate(prefix))
        c = sum(x*y*matrix[i][j] for i,x in enumerate(prefix) for j,y in enumerate(prefix)) - bound
        discriminant = b*b-4*a*c
        if discriminant<=0:
            continue
        radius = isqrt(discriminant-1)
        low = -((radius+b)//(2*a))
        high = (radius-b)//(2*a)
        if low<=high:
            yield prefix,low,high


@cache
def mobius_divisors(n):
    primes=[]
    trial=2
    while trial*trial<=n:
        if n%trial==0:
            primes.append(trial)
            while n%trial==0:
                n//=trial
        trial+=1
    if n>1:
        primes.append(n)
    ans=[(1,1)]
    for p in primes:
        ans += [(p*d,-sign) for d,sign in ans]
    return ans


def count_primitive(matrix, bound):
    count=0
    for prefix,lo,hi in slices(matrix,bound):
        g=gcd(*prefix)
        if g:
            count+=sum(sign*(hi//d-(lo-1)//d) for d,sign in mobius_divisors(g))
        else:
            count+=(lo<=-1<=hi)+(lo<=1<=hi)
    assert count%2==0
    return count//2


def short_directions(d,basis,lower_matrix):
    for prefix,lo,hi in slices(lower_matrix,DIRECTION_HEIGHT):
        for final in range(lo,hi+1):
            v=(*prefix,final)
            if gcd(*v)!=1 or next(x for x in v if x)<0:
                continue
            point=None
            for p,n in zip(basis,v,strict=True):
                part=mul(p,abs(n))
                point=add(point,part if n>=0 else neg(part))
            assert point is not None
            low,high=height_interval(16*d,point)
            if low>=DIRECTION_HEIGHT:
                continue
            if high>=DIRECTION_HEIGHT:
                low,high=height_interval(16*d,point,7)
            if low<DIRECTION_HEIGHT:
                yield ' '.join(map(str,v)),str(low),str(high)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('saturated')
    parser.add_argument('directions')
    parser.add_argument('counts')
    args=parser.parse_args()
    with Path(args.directions).open('w',newline='') as dirs, Path(args.counts).open('w',newline='') as counts:
        out=csv.writer(dirs,lineterminator='\n')
        counts_out=csv.writer(counts,lineterminator='\n')
        out.writerow(['d','vector','height_lo','height_hi'])
        counts_out.writerow(['d','rank','torsion','full_count_lo','full_count_hi','direction_count'])
        for d,_,basis,torsion in sorted(saturation(args.saturated)):
            lower,upper=height_matrices(16*d,basis)
            cap=Fraction(HEIGHT_SUM,14 if len(torsion)==1 else 3)
            short=list(short_directions(d,basis,lower))
            raw_lo=count_primitive(upper,cap)
            raw_hi=count_primitive(lower,cap)
            assert raw_lo<=raw_hi
            out.writerows([d,*r] for r in short)
            counts_out.writerow([d,len(basis),len(torsion),raw_lo,raw_hi,len(short)])
            dirs.flush()
            counts.flush()


if __name__=='__main__':
    main()
