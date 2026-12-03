#!/usr/bin/env python3
"""Search the higher-contact family p = 1 - 3q²/2 + Bq³, B,q > 0."""

import argparse
from collections import Counter
from fractions import Fraction as Q
import json
from math import gcd, lcm

from cypari2 import Pari

pari = Pari()


def family(B, q):
    h = -Q(3, 2) + B*q if isinstance(q, Q) else -pari(3)/2 + B*q
    j = 2*B + q*h*h
    m = 1 + q**3*j
    w = 2*q*j*(m*m+m+1)
    a = 3*m - q*h*m - q*q*j
    b = 6*m-a
    c = 3 + q*h - q*q*j*(m+1)
    d = 6-c
    row = (-h*(m+1)+q*j*m+3*q*q*j)*(a+c) + q*q*j*a*a
    col = q*j*(3*q-q*q*h-m-2)*(a+d) + q*q*j*a*a
    a,b,c,d = (w*q*r for r in (a,b,c,d))
    u,u1 = row-c,m*row-a
    v,v1 = a-m*col,d-col
    return w, (a,c,v,d,b,v1,u,u1), u**3+v**3-a**3


def ratios(height):
    return sorted(Q(m,n) for n in range(1,height+1) for m in range(1,height+1) if gcd(m,n)==1)


def branch(B):
    t = pari('q')
    b = pari(B.numerator)/B.denominator
    den, _, f = family(b,t)
    N = f/den**3
    num, den = pari.numerator(N), pari.denominator(N)
    nf, df = num.factor(), den.factor()
    def profile(factors):
        return [(int(u.poldegree('q')), int(v)) for u,v in zip(factors[0],factors[1])]
    np, dp = profile(nf), profile(df)
    inf = (int(num.poldegree('q'))-int(den.poldegree('q'))) % 3 != 0
    points = sum(d for d,m in np+dp if m % 3)+inf
    return dict(B=str(B), numerator=np, denominator=dp, infinity=inf,
                branch_points=points, genus=points-2 if points else None)


def forced_contact(B):
    q = pari('q')
    b = pari(B.numerator)/B.denominator
    scale, cells, corner = family(b,q)
    f = (cells[6] + 4*b*b*q*q*scale)**3 - corner
    order = int(f.valuation('q'))
    f /= q**order
    f /= pari.content(f)
    primes = (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
    obstruction = next((p for p in primes if int(f.pollead('q')) % p and
                        all(int(f.subst('q',x)) % p for x in range(p))),None)
    roots = []
    if obstruction is None:
        for g in f.factor()[0]:
            if g.poldegree('q') == 1:
                q0 = -g.polcoef(0,'q')/g.pollead('q')
                roots.append(dict(q=str(q0), pole=bool(scale.subst('q',q0)==0)))
    return dict(B=str(B), order=order, degree=int(f.poldegree('q')),
                projective_obstruction=obstruction, roots=roots)


def cube_root(v):
    a, b = v.numerator, v.denominator
    u = int(pari.sqrtnint(abs(a),3))*(-1 if a<0 else 1)
    z = int(pari.sqrtnint(b,3))
    return Q(u,z) if u**3==a and z**3==b else None


def primitive(roots):
    scale = lcm(*(x.denominator for x in roots))
    cells = tuple(int(scale*x) for x in roots)
    g = gcd(*cells)
    return tuple(x//g for x in cells), Q(scale,g)


def search(Bs, height):
    counts = Counter()
    controls = []
    for B in Bs:
        for q in ratios(height):
            counts['pairs'] += 1
            if B*q == Q(3,2):
                counts['line_p_equal_1'] += 1
                continue
            den, scaled, g = family(B,q)
            if not den:
                counts['pole'] += 1
                continue
            roots = tuple(x/den for x in scaled)
            if min(roots)<=0 or len(set(roots)) != 8:
                counts['nonpositive_or_repeated'] += 1
                continue
            counts['eight_roots'] += 1
            C = g/den**3
            if C <= 0:
                counts['nonpositive_corner'] += 1
                continue
            a,c,v,d,b,v1,u,u1 = roots
            assert a**3+b**3 == c**3+d**3
            assert u1**3-u**3 == c**3-a**3 and v1**3-v**3 == d**3-a**3
            assert C == u**3+v**3-a**3
            if C in (x**3 for x in roots):
                counts['repeated_corner'] += 1
                continue
            ninth = cube_root(C)
            if ninth is not None:
                full, _ = primitive((v1,c,u,a,ninth,b,u1,d,v))
                grid = [list(full[k:k+3]) for k in (0,3,6)]
                sums = [sum(x**3 for x in row) for row in grid]
                sums += [sum(grid[i][j]**3 for i in range(3)) for j in range(3)]
                assert min(full)>0 and len(set(full))==9 and len(set(sums))==1
                print(json.dumps(dict(witness_original_roots=grid,sum=sums[0],B=str(B),q=str(q))),flush=True)
                raise SystemExit(80)
            cells, scale = primitive(roots)
            controls.append((max(cells), B, q, cells, C*scale**3))
    print(json.dumps(dict(counts=counts,B=len(Bs),q=len(ratios(height)))))
    for h,B,q,cells,C in sorted(controls)[:12]:
        print(json.dumps(dict(B=str(B),q=str(q),max_root=h,roots=cells,corner=str(C))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--B-height', type=int, default=5)
    parser.add_argument('--q-height', type=int, default=36)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--branches', action='store_true')
    mode.add_argument('--forced', action='store_true')
    parser.add_argument('--B', type=Q, nargs='+')
    args = parser.parse_args()
    Bs = args.B or ratios(args.B_height)
    if args.branches:
        for B in Bs:
            print(json.dumps(branch(B)),flush=True)
    elif args.forced:
        for B in Bs:
            print(json.dumps(forced_contact(B)),flush=True)
    else:
        search(Bs,args.q_height)


if __name__ == '__main__':
    main()
