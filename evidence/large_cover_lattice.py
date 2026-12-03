"""Exact minimum coefficient size for the nine local conditions."""

from ast import literal_eval
from fractions import Fraction
from math import floor, isqrt, prod
from pathlib import Path
import re

from large_cover_tail import forced_denominators


MODULUS = 7560


def condition_rows():
    pattern = re.compile(r"prime (\d+) modulus (\d+) coefficients (\[[^\]]+\]) cube multiplier (\d+) primitive True")
    path = Path(__file__).with_name("large-cover-formal.log")
    rows = []
    for line in path.read_text().splitlines():
        match = pattern.fullmatch(line)
        if match:
            p, cube_mod = map(int, match.group(1,2))
            row = literal_eval(match.group(3))
            assert cube_mod == p**3 and len(row) == 5 and row[0] % p
            multiplier = int(match.group(4))
            assert 0 < multiplier < p
            rows.append((p, row, multiplier))
    assert tuple(p for p, _, _ in rows) == tuple(forced_denominators(MODULUS))
    return rows


def crt_basis(conditions):
    modulus, residues = 1, [0]*4
    for p, row in conditions:
        m = p*p
        u = pow(row[0],-1,m)
        inverse = pow(modulus,-1,m)
        residues = [r + modulus*((-u*x-r)*inverse % m) for r,x in zip(residues,row[1:])]
        modulus *= m
    return [[modulus,0,0,0,0]] + [[r,*(int(i==j) for i in range(4))] for j,r in enumerate(residues)]


def dot(left, right):
    return sum(x*y for x,y in zip(left,right))


def gram_schmidt(basis):
    orthogonal, mu, norms = [], [], []
    for vector in basis:
        row = list(map(Fraction,vector))
        entries = []
        for orth, norm in zip(orthogonal,norms):
            coefficient = dot(row,orth)/norm
            entries.append(coefficient)
            row = [x-coefficient*y for x,y in zip(row,orth)]
        mu.append(entries)
        orthogonal.append(row)
        norms.append(dot(row,row))
    return mu,norms


def lll(basis):
    k = 1
    mu,norms = gram_schmidt(basis)
    while k < len(basis):
        for j in range(k-1,-1,-1):
            q = round(mu[k][j])
            if q:
                basis[k] = [x-q*y for x,y in zip(basis[k],basis[j])]
                mu,norms = gram_schmidt(basis)
        if norms[k] >= (Fraction(3,4)-mu[k][k-1]**2)*norms[k-1]:
            k += 1
        else:
            basis[k],basis[k-1] = basis[k-1],basis[k]
            mu,norms = gram_schmidt(basis)
            k = max(1,k-1)
    return basis,mu,norms


def shortest_sup(basis, mu, norms, bound, cube_conditions=()):
    dimension = len(basis)
    current = [0]*dimension
    best = None
    checked = 0
    columns = list(zip(*basis))

    def enumerate_from(i, norm):
        nonlocal best,bound,checked
        remaining = dimension*(bound-1)**2-norm
        if remaining < 0:
            return
        if i < 0:
            checked += 1
            point = [dot(current,column) for column in columns]
            size = max(map(abs,point))
            if 0 < size < bound and all(dot(point,row) % m in allowed
                                        for m,row,allowed in cube_conditions):
                best,bound = point,size
            return
        center = sum((current[j]*mu[j][i] for j in range(i+1,dimension)),Fraction(0))
        a,d = center.numerator,center.denominator
        limit = isqrt(floor(remaining*d*d/norms[i]))
        lower,upper = -((limit+a)//d), (limit-a)//d
        for coefficient in range(lower,upper+1):
            current[i] = coefficient
            enumerate_from(i-1,norm+norms[i]*(coefficient+center)**2)

    enumerate_from(dimension-1,Fraction(0))
    return bound,best,checked


def main():
    conditions = condition_rows()
    basis = crt_basis((p, row) for p, row, _ in conditions)
    index = basis[0][0]
    basis,mu,norms = lll(basis)
    assert all(dot(v,row) % (p*p) == 0 for v in basis for p,row,_ in conditions)
    assert prod(norms) == index**2
    radius = min(max(map(abs,vector)) for vector in basis)
    bound,point,checked = shortest_sup(basis,mu,norms,radius+1)
    assert point is not None
    print("lattice index",index)
    print("reduced basis",basis)
    print("linear minimum sup norm",bound,"attained by",point)
    print("enumerated vectors",checked,"coefficient bound after scaling",MODULUS*bound, flush=True)

    cube_conditions = [(p**3, row, {p*p*(multiplier*c**3 % p) for c in range(p)})
                       for p,row,multiplier in conditions]
    # A nonzero vector in p*L for every p satisfies all cube conditions.
    max_radius = bound * prod(p for p,_,_ in conditions)
    radius = bound
    while True:
        size,point,checked = shortest_sup(basis,mu,norms,radius+1,cube_conditions)
        print("cube radius",radius,"enumerated vectors",checked, flush=True)
        if point is not None:
            print("cube minimum sup norm",size,"attained by",point)
            print("coefficient bound after scaling",MODULUS*size)
            break
        assert radius < max_radius
        radius = min(2 * radius, max_radius)


if __name__ == "__main__":
    main()
