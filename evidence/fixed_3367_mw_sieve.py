"""Finite Mordell–Weil sieve on the known trace-zero subgroup, with poles included."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt
import sys

H, K = 721, 35929
ROWS = ((2, 9, 33), (15, 16, 34))


def add(P, Q, p, kappa):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    z, w = Q
    if x == z:
        if (y+w) % p == 0:
            return None
        slope = (3*x*x+18*x-6*kappa) * pow(2*y, -1, p) % p
    else:
        slope = (w-y) * pow(z-x, -1, p) % p
    x3 = (slope*slope-9-x-z) % p
    return x3, (slope*(x-x3)-y) % p


def multiples(P, count, p, kappa):
    points = [None]
    for _ in range(count):
        points.append(add(points[-1], P, p, kappa))
    return points


def quotient_classes(p, kappa):
    squares = {}
    for y in range(p):
        squares.setdefault(y*y % p, []).append(y)
    points = [None] + [(x, y) for x in range(p)
                     for y in squares.get((x**3+(3*x-kappa)**2) % p, ())]
    subgroup = {multiples(P, MODULUS, p, kappa)[-1] for P in points}
    classes = {}
    for P in points:
        if P not in classes:
            for Q in subgroup:
                classes[add(P, Q, p, kappa)] = P
    assert len(classes) == len(points)
    return classes, len(points)//len(subgroup)


def adjusted_image(t, u, tau, p, h, kappa):
    if t is None:
        return None  # The pole t = infinity maps to the base point T before adjustment.
    minus_base = (0, -kappa % p)
    if u is None:
        P = minus_base  # The pole t = -K maps to -T.
    elif (u+tau) % p == 0:
        P = None
    else:
        X = kappa*tau*u*pow(u+tau, -2, p) % p
        Y = kappa*(2*t+h-u**3)*pow(u+tau, -3, p) % p
        assert (Y*Y-X**3-(3*X-kappa)**2) % p == 0
        P = X, Y
    return add(P, minus_base, p, kappa)


def point_charts(p, h):
    cubes = {}
    for x in range(p):
        cubes.setdefault(x**3 % p, []).append(x)
    yield None, None
    for t in range(p):
        factors = t, (t+h) % p, (t+K) % p
        if not all(x in cubes for x in factors):
            continue
        x, y, z = factors
        if not z:
            yield t, None
            continue
        for u in cubes[x*y*pow(z, -1, p) % p]:
            yield t, u


def mark_chart(row, p):
    x, y, z = row
    u = Fraction(x*y, z)
    umod = u.numerator*pow(u.denominator, -1, p) % p if u.denominator % p else None
    return x**3 % p, umod


def sieve(h, rows):
    survivors = set(product(range(MODULUS), range(MODULUS), range(3)))
    pole_classes = {}
    for p in range(5, 400, 2):
        if any(p % d == 0 for d in range(3, isqrt(p)+1, 2)) or gcd(p, h*K*(K-h)) != 1:
            continue
        taus = [t for t in range(p) if (t**3-h) % p == 0]
        if not taus:
            continue
        kappa = 4*(K-h)*pow(h, -1, p) % p
        classes, size = quotient_classes(p, kappa)
        if size == 1:
            continue
        allowed = {tuple(classes[adjusted_image(t, u, tau, p, h, kappa)] for tau in taus)
                   for t, u in point_charts(p, h)}
        multiples_by_tau = []
        for tau in taus:
            basis = [adjusted_image(*mark_chart(row, p), tau, p, h, kappa) for row in rows]
            multiples_by_tau.append([multiples(P, MODULUS-1, p, kappa) for P in basis]
                                    + [multiples((0, kappa), 2, p, kappa)])
        before = len(survivors)
        def reduce_coefficients(a, b, j):
            return tuple(classes[add(add(A[a], B[b], p, kappa), T[j], p, kappa)]
                         for A, B, T in multiples_by_tau)

        survivors = {coefficients for coefficients in survivors
                     if reduce_coefficients(*coefficients) in allowed}
        if MODULUS == 6 and p % 3 == 1:
            zero_tuple = (classes[None],)*len(taus)
            pole_classes[p] = {coefficients for coefficients in survivors
                               if reduce_coefficients(*coefficients) == zero_tuple}
        if len(survivors) < before:
            print('p, degree-one places, quotient size, allowed tuples, survivors:',
                  p, taus, size, len(allowed), len(survivors))
        assert {(0, 0, 0), (1, 0, 0), (0, 1, 0)} <= survivors
    print('surviving (row coefficients, torsion coefficient mod 3):', sorted(survivors))
    for p, pole in pole_classes.items():
        print('split denominator prime and compatible survivors:', p, sorted(pole & survivors))


if __name__ == "__main__":
    for modulus in (tuple(map(int, sys.argv[1:])) or (2, 6)):
        MODULUS = modulus
        print('M =', modulus)
        for h, rows in ((H, ROWS), (K-H, [tuple(-x for x in row[::-1]) for row in ROWS])):
            print('h =', h)
            sieve(h, rows)
