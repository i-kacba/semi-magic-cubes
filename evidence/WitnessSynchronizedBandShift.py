#!/usr/bin/env python3
"""Move a full band by a common elliptic translation and test a root lattice."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, lcm
from pathlib import Path
from sys import argv, set_int_max_str_digits

from cypari2 import Pari

from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import add, point
from WitnessRationalSupport import witness


SEEDS = (((32, 135, 183), (129, 166, 202)), ((74, 291, 555), (333, 394, 592)),
         ((176, 699, 1227), (765, 922, 1318)))
CLASSES = (1, 2, 3)


def neg(p):
    return p[0], -p[1]


def recover(D, p):
    if p is None or not p[0]:
        return None
    x, y = p
    y = -abs(y)
    u,v = (-y-36*D)/(6*x),(36*D-y)/(6*x)
    return (u,v) if 0 < u < v else None


def band_of(rows, i, j, reverse):
    D = rows[1][0]**3-rows[0][0]**3
    marks = [point(D,*c) for c in zip(*rows,strict=True)]
    p,q = (marks[j],marks[i]) if reverse else (marks[i],marks[j])
    T = add(p,neg(q))
    cols = [recover(D,add(s,T)) for s in marks]
    if any(c is None for c in cols) or len({v for c in cols for v in c}) != 6:
        return None
    assert all(v**3-u**3==D for u,v in cols)
    return tuple(zip(*sorted(cols)))


def factor(N, pari):
    fs = pari(N).factor()
    return [(int(a),int(e)) for a,e in zip(*fs,strict=True)]


def divisors(fs):
    ds = [1]
    for p,e in fs:
        ds = [d*p**i for d in ds for i in range(e+1)]
    return ds


def pairs(N, fs):
    assert N > 0
    for d in divisors(fs):
        if d**3 >= N:
            continue
        disc = 12*(N//d)-3*d*d
        s = isqrt(disc)
        if s*s == disc and s > 3*d and (s-3*d)%6 == 0:
            a = (s-3*d)//6
            assert a**3+N == (a+d)**3
            yield a,a+d


def classes(old, width, pari):
    M = old[0][1]**3-old[0][0]**3
    N = old[0][2]**3-old[0][0]**3
    assert N == old[1][2]**3-old[1][0]**3 and M == old[1][1]**3-old[1][0]**3
    a, _, b = old[0]
    fs = sorted((Counter(dict(factor(b-a,pari))) + Counter(dict(factor(a*a+a*b+b*b,pari)))).items())
    assert N == num_from(fs)
    cases = []
    for extension in CLASSES:
        d=Counter(dict(fs))
        if extension != 1:
            d[extension] += 3
        rs = sorted(set(pairs(N*extension**3, sorted(d.items()))))
        new = []
        old_vals = { (a*extension)**3 for row in old for a in row }
        for a,b in rs:
            t = a**3+M*extension**3
            all_values = old_vals | {a**3,b**3,t}
            if t<=0 or len(all_values)!=9:
                continue
            grid = tuple(tuple((r*extension)**3 for r in row) for row in old)+((a**3,t,b**3),)
            vals = square(grid)
            assert len({sum(r) for r in (*vals,*zip(*vals))}) == 1
            z = cube_root(Q(t))
            if z is not None:
                witness(square(tuple(tuple(Q(r*extension) for r in row) for row in old)+((Q(a),z,Q(b)),)))
            new.append(dict(outer=[a,b],ninth=t))
        cases.append(dict(extension=extension,pairs=[list(p) for p in rs],positive_distinct=new))
    return dict(width=width,integral=old,outer_gap=N,factors=fs,cases=cases)


def num_from(fs):
    n=1
    for p,e in fs:
        n *= p**e
    return n


def main():
    set_int_max_str_digits(0)
    pari=Pari()
    pari.allocatemem(16 << 20, 128 << 20, silent=True)
    original={tuple(tuple(Q(x,r[0][0]) for x in row) for row in r) for r in SEEDS}
    for k,data in enumerate(SEEDS):
        rows=tuple(tuple(map(Q,row)) for row in data)
        records=[]
        for (i,j),r in product(combinations(range(3),2),(False,True)):
            label=[i,j,r]
            band=band_of(rows,i,j,r)
            if band is None:
                records.append(dict(label=label))
                continue
            projective=tuple(tuple(x/band[0][0] for x in row) for row in band)
            assert projective not in original
            width=lcm(*(x.denominator for row in band for x in row))
            old=tuple(tuple(int(x*width) for x in row) for row in band)
            print(json.dumps(dict(seed=k,label=label,
                                  **classes(old,width,pari))),flush=True)
            records.append(dict(label=label,new_band=True))
        print(json.dumps(dict(seed=k,labels=records)),flush=True)


def lean_data(path):
    pari=Pari()
    pari.allocatemem(16 << 20, 128 << 20, silent=True)
    records = [r for line in Path(path).read_text().splitlines()
               if 'integral' in (r := json.loads(line))]
    expected = {(0,1,2,False),(0,1,2,True),(1,1,2,True),(2,1,2,True)}
    assert {(r['seed'],*r['label']) for r in records} == expected
    known = {2}
    chain = []

    def certify(p):
        if p in known:
            return
        fs = factor(p-1,pari)
        assert num_from(fs) == p-1
        for q,_ in fs:
            certify(q)
        a = next(g for g in range(2,p) if pow(g,p-1,p)==1 and
                 all(pow(g,(p-1)//q,p)!=1 for q,_ in fs))
        chain.append((p,a,fs))
        known.add(p)

    for rec in records:
        for p,_ in rec['factors']:
            certify(p)
    certify(3)

    def form(fs):
        return '[' + ','.join(f'({p},{e})' for p,e in fs) + ']'

    print("import WitnessFixedSumFactor")
    print()
    print("/-! Exact root lattices and prime certificates for the four translated bands. -/")
    print()
    print("namespace OMA.WitnessSynchronizedBandShift")
    print()
    print("abbrev Label := Fin 3 × Fin 3 × Fin 3 × Bool")
    print("abbrev Roster := Label × ℕ × (Fin 3 → ℕ × ℕ) × List (ℕ × ℕ)")
    print("def reports : List Roster := [")
    for rec in records:
        k,i,j,r = rec['seed'],*rec['label']
        cols = ','.join(f'({a},{b})' for a,b in zip(*rec['integral'],strict=True))
        print(f"  (({k},{i},{j},{str(r).lower()}),{rec['width']},![{cols}],{form(rec['factors'])}),")
    print("]")
    print()
    print("def chain : List (ℕ × ℕ × List (ℕ × ℕ)) := [")
    for q,a,fs in chain:
        print(f"  ({q},{a},{form(fs)}),")
    print("]")
    print()
    print("end OMA.WitnessSynchronizedBandShift")


if __name__ == '__main__':
    set_int_max_str_digits(0)
    if len(argv)>1:
        lean_data(argv[1])
    else:
        main()
