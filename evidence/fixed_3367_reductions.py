"""Finite-field rank witnesses for the fixed-shape genus-two quotients."""
from fractions import Fraction
from math import gcd, isqrt

H, K = 721, 35929
ROWS = ((2, 9, 33), (15, 16, 34))


def mod(a, p):
    a = Fraction(a)
    return a.numerator * pow(a.denominator, -1, p) % p


def reduce_point(h, k, u, t, p, tau):
    kappa = mod(Fraction(4*(k-h), h), p)
    if u.denominator % p == 0:
        return 0, (-kappa) % p
    u = mod(u, p)
    v = (2*t+h-u**3) % p
    if (u+tau) % p == 0:
        return None
    X = kappa*tau*u*pow(u+tau, -2, p) % p
    Y = kappa*v*pow(u+tau, -3, p) % p
    assert (Y*Y-X**3-(3*X-kappa)**2) % p == 0
    return X, Y


def legendre(a, p):
    c = pow(a % p, (p-1)//2, p)
    return -1 if c == p-1 else c


def recipes(h, k, points):
    seen = {}
    for p in range(5, 2000, 2):
        if any(p % d == 0 for d in range(3, isqrt(p)+1, 2)) or gcd(p, h*k*(k-h)) != 1:
            continue
        taus = [t for t in range(p) if (t**3-h) % p == 0]
        if not taus:
            continue
        kappa = mod(Fraction(4*(k-h), h), p)
        ysquare = [(x**3+(3*x-kappa)**2) % p for x in range(p)]
        num = p+1+sum(legendre(y, p) for y in ysquare)
        if num % 2:
            if 'odd' not in seen:
                seen['odd'] = (p, taus[0], kappa, num, None)
            continue
        roots = [r for r, y in enumerate(ysquare) if y == 0]
        if len(roots) != 1:
            continue
        root = roots[0]
        for tau in taus:
            reductions = [reduce_point(h, k, u, t, p, tau) for u, t in points]
            chars = tuple(1 if P is None else legendre(P[0]-root if P[0] != root else
                          3*root**2+18*root-6*kappa, p) for P in reductions)
            if chars != (1, 1) and chars not in seen:
                seen[chars] = (p, tau, kappa, num, root, reductions)
        if 'odd' in seen and len(seen) == 4:
            break
    return seen


for name, h, k, rows in (
        ('first extreme', H, K, ROWS),
        ('reflected extreme', K-H, K, [tuple(-x for x in row[::-1]) for row in ROWS]),
        ('middle denominator', K, H, [(x, z, y) for x, y, z in ROWS]),
):
    points = [(Fraction(x*y, z), x**3) for x, y, z in rows]
    print(name, 'h, k, rational marks:', h, k, points)
    for key, row in recipes(h, k, points).items():
        print(key, row)
