#!/usr/bin/env python3
"""Find exceptional rational slopes for the leading mixed-secant family."""

import argparse
from fractions import Fraction
import json

import cypari2


pari = cypari2.Pari()
pard = pari('s')
slope = pari('L')


def family(L):
    s = pard
    a = (8 - (L - 1)**3) * s**2 - 3 * (L - 1)**2 * s - 3 * (L - 1)
    b = ((L + 1)**3 + 8) * s**2 + 3 * (L + 1)**2 * s + 3 * (L + 1)
    c = -(L**2 + 3)**2 * s**3 - 4 * L * (L**2 + 3) * s**2 - 6 * (L**2 + 1) * s - 3 * (L - 1)
    d = (L**2 + 3)**2 * s**3 + 4 * L * (L**2 + 3) * s**2 + 6 * (L**2 + 1) * s + 3 * (L + 1)
    if pari.simplify(a**3 + b**3 - c**3 - d**3) != 0:
        raise ArithmeticError('rectangle identity')
    u, u1 = secant(a, c, d, b)
    v, v1 = secant(-d, -a, c, b)
    if pari.simplify(u1**3 - u**3 - (c**3 - a**3)) != 0:
        raise ArithmeticError('row identity')
    if pari.simplify(v1**3 - v**3 - (d**3 - a**3)) != 0:
        raise ArithmeticError('column identity')
    return [a, b, c, d, u, u1, v, v1], pari.simplify(u**3 + v**3 - a**3)


def secant(x, y, x1, y1):
    dx, dy = x1 - x, y1 - y
    lam = -1 - 3 * (y * dy**2 - x * dx**2) / (dy**3 - dx**3)
    return pari.simplify(-y - lam * dy), pari.simplify(-x - lam * dx)


def factor_list(f):
    fac = pari.factor(f)
    return [(fac[i, 0], int(fac[i, 1])) for i in range(int(pari.matsize(fac)[0]))]


def squarefree_profile(f):
    return [(int(pari.poldegree(fac, 's')), mult) for fac, mult in factor_list(f)]


def specialized(L):
    l = pari(L.numerator) / L.denominator
    try:
        cells, corner = family(l)
    except cypari2.PariError as exc:
        print(json.dumps({'L': str(L), 'pole': str(exc)}), flush=True)
        return
    num, den = pari.numerator(corner), pari.denominator(corner)
    factors = squarefree_profile(num) + squarefree_profile(den)
    inf = int(pari.poldegree(den, 's') - pari.poldegree(num, 's')) % 3
    branch = sum(deg for deg, mult in factors if mult % 3) + bool(inf)
    repeated = any(cells[i] == cells[j] for i in range(8) for j in range(i))
    positive = None
    for m in range(1, 200):
        for t in (pari(m) / 200, -pari(m) / 200):
            values = [pari.subst(f, 's', t) for f in cells + [corner]]
            if min(values) > 0 and len(set(map(str, values[:8]))) == 8:
                positive = str(t)
                break
        if positive is not None:
            break
    print(json.dumps(dict(L=str(L), genus=branch - 2 if branch else None,
                          branch=branch, factors=factors, infinity=inf,
                          repeated=repeated, positive=positive, corner=str(corner))), flush=True)


def generic(disc):
    _, corner = family(slope)
    num, den = pari.numerator(corner), pari.denominator(corner)
    num_degree = int(pari.poldegree(num, 's'))
    den_degree = int(pari.poldegree(den, 's'))
    print(json.dumps({'num_degree': num_degree, 'den_degree': den_degree}), flush=True)
    if not disc:
        return
    content = pari.content(num)
    num = num / content
    lead = pari.pollead(num, 's')
    print(json.dumps({'content': str(content), 'num_leading': str(lead),
                      'den_leading': str(pari.pollead(den, 's'))}), flush=True)
    disc = pari.poldisc(num, 's')
    print(json.dumps({'discriminant_degree': int(pari.poldegree(disc, 'L'))}), flush=True)
    factors = factor_list(disc)
    print(json.dumps({'disc_factors': [(int(pari.poldegree(f, 'L')), n) for f, n in factors],
                      'linear': [(str(f), n) for f, n in factors if pari.poldegree(f, 'L') == 1]}), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('slopes', nargs='*', type=Fraction)
    parser.add_argument('--generic', action='store_true')
    parser.add_argument('--disc', action='store_true')
    args = parser.parse_args()
    pari.allocatemem(128 * 1024**2, 1024**3, silent=True)
    for L in args.slopes:
        specialized(L)
    if args.generic or args.disc:
        generic(args.disc)
