#!/usr/bin/env python3
"""Invert the two-secant chart at a fixed width and ninth-root fraction."""

import json
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt
from pathlib import Path

from WitnessFermatCycle import cube_root
from WitnessRationalSupport import witness


def labels(lo):
    return [(m, n) for n in range(1, 17) for m in range(1, n)
            if lo * m > n and gcd(m, n) == 1]


def coeffs(width, fraction):
    m, n = width
    a, b = fraction
    return (b**3 * (m**3 - 3*m*m*n - 21*m*n*n - n**3),
            b**3 * (72*m**3 - 72*m*n*n),
            b**3 * (270*m**3 - 54*m*n*n) - 216*a**3*m**3,
            216*m**3 * (b**3 - a**3))


def eval_homogeneous(c, u, v):
    return ((c[0]*u + c[1]*v)*u + c[2]*v*v)*u + c[3]*v**3


def excludes(c, p):
    return c[0] % p != 0 and all(
        eval_homogeneous(c, k, 1) % p != 0
        for k in {(r**3 - 1) % p for r in range(p)}
    )


def emit(**data):
    print(json.dumps(data), flush=True)


def support(roots):
    a = sorted(Q(root) for root in roots if root is not None)
    return tuple(root/a[0] for root in a)


def controls():
    corner_archive = {
        support(json.loads(line)["cells"].values())
        for line in Path("witness_search_eight_cube_examples.jsonl").read_text().splitlines()
    }
    crossing_archive = {
        support(root for row in json.loads(line)["square_roots"] for root in row)
        for line in Path("witness_fixed_sum.eight_cube.jsonl").read_text().splitlines()
    }
    for t, mu in ((Q(5,7), Q(124,91)), (Q(5,12), Q(169,148)), (Q(7,13), Q(16,13))):
        roots = lift(t, mu)
        x,y,z,u,v,e,w,s = roots
        assert 0 < x < y < z and x < u < w and y < v < s and u < v < e
        assert len(set(roots)) == 8
        ninth = w**3 + z**3 - x**3
        assert ((w+z)/2)**3 < ninth < (w+z)**3 and ninth > max(roots)**3
        expected = square(tuple(r**3 for r in roots)+(ninth,))
        totals = {sum(line) for line in (*expected, *zip(*expected))}
        assert len(totals) == 1
        r = cube_root(ninth)
        if r is not None:
            witness(square((*roots, r)))
        emit(control=dict(width=str(t), mu=str(mu), roots=list(map(str, roots)),
                          ninth=str(ninth), common_sum=str(totals.pop()),
                          corner_archive=support(roots) in corner_archive,
                          crossing_archive=support(roots) in crossing_archive))


def lift(t, mu):
    k = mu**3 - 1
    if not 0 < k < 3*t*t:
        return None
    sq = (3*t*t - k)/(3*mu)
    numerator, denominator = isqrt(sq.numerator), isqrt(sq.denominator)
    if Q(numerator, denominator)**2 != sq:
        return None
    d = Q(numerator, denominator)
    x, v, y, u = (1-t)/2, (1+t)/2, (mu-d)/2, (mu+d)/2
    w, z = ((3*mu*t + sign*(2*mu**3+1)*d)/(2*k) for sign in (-1, 1))
    s = (w+y)/mu - x
    e = (z+u)/mu - x
    return x,y,z,u,v,e,w,s


def square(entries):
    grid = (entries[:3], entries[3:6], entries[6:])
    return tuple(tuple(grid[(i+j)%3][(2*i+j)%3] for j in range(3)) for i in range(3))


def reconstruct(t, f, mu):
    roots = lift(t, mu)
    if roots is None:
        return "no nondegenerate rectangle lift"
    x, _, z, _, _, _, w, _ = roots
    r = f*(w+z)
    assert w**3 + z**3 == x**3 + r**3
    roots = (*roots, r)
    if min(roots) <= 0 or len(set(roots)) != 9:
        return "sign or repeat"
    witness(square(roots))


def run():
    from sympy import Poly, symbols

    controls()
    widths, fractions = labels(4), labels(2)
    primes = [7, 13, 19, 31, 37, 43, 61, 67, 73]
    x = symbols("x")
    rejects, exceptions = [], []
    for width, fraction in product(widths, fractions):
        c = coeffs(width, fraction)
        p = next((p for p in primes if excludes(c,p)), None)
        if p is not None:
            rejects.append([*width, *fraction, p])
            continue
        roots = Poly(sum(a*x**i for i, a in enumerate(reversed(c))), x).ground_roots()
        images = []
        for k in sorted(map(Q, roots)):
            mu = cube_root(k+1)
            outcome = "no positive cube" if mu is None else reconstruct(Q(*width), Q(*fraction), mu)
            images.append({"k": str(k), "mu": str(mu), "result": outcome})
        exceptions.append(dict(width=width, fraction=fraction, roots=images))
    emit(widths=len(widths), fractions=len(fractions), rejects=len(rejects), exceptions=len(exceptions))
    emit(certificates=rejects, exact=exceptions)


if __name__ == "__main__":
    run()
