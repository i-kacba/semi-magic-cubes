"""Exact arithmetic for edge_product_grid_gluing.md. Optional PARI rank certificate."""

from fractions import Fraction as F
from itertools import product
from math import prod
import sys


def rectangle(a, b, c, d):
    assert min(a, b, c, d) > 0 and len({a, b, c, d}) == 4
    assert a**3 + d**3 == b**3 + c**3
    m = b + c - a - d
    n = b*b + c*c - a*a - d*d
    P = (b-a)*(c-a)*(d-b)*(d-c)
    assert m > 0 and n > 0 and m**4 + 3*n*n == 12*P
    return m, n, P


def add(A, Q, R, p):
    if Q is None:
        return R
    if R is None:
        return Q
    x, y = Q
    u, v = R
    if x == u and (v+y) % p == 0:
        return None
    slope = ((3*x*x + A)*pow(2*y, -1, p) if Q == R
             else (v-y)*pow(u-x, -1, p)) % p
    h = (slope*slope-x-u) % p
    return h, (slope*(x-h)-y) % p


def mul(A, Q, k, p):
    R = None
    while k:
        if k % 2:
            R = add(A, R, Q, p)
        Q = add(A, Q, Q, p)
        k //= 2
    return R


def local_image_mod_256(A, primes):
    modulus = 256
    squares = {x*x % modulus for x in range(modulus)}
    fourths = {pow(x, 4, modulus) for x in range(modulus)}
    divisors = {prod(p for p, keep in zip(primes, mask) if keep)
                for mask in product([False, True], repeat=len(primes))}
    if A < 0:
        divisors |= {-e for e in divisors}
    return sorted(e for e in divisors if any(
        (e*f + A//e) % modulus in squares or (e + A//e*f) % modulus in squares
        for f in fourths))


def main():
    examples = [(9, 5645640, (8289411, 21578755, 27755286, 31366390)),
                (27, 2, (1, 9, 10, 12))]
    for D, t, roots in examples:
        m, n, P = rectangle(*roots)
        assert P == D*t**4
        X, Y = F(-m*m, 3*t*t), F(m*n, 3*t**3)
        assert Y*Y == X**3 - F(4*D, 3)*X
        print('rectangle', roots, 'D, t, z, (X,Y)', D, t, F(n, m*m), (X, Y))

    a, b, c = (119, 168, 668)
    d, e, f = (378, 385, 705)
    assert d**3-a**3 == e**3-b**3 == f**3-c**3
    A = -108*8029
    Qs = []
    for roots, t in [((a, b, d, e), 7), ((b, c, e, f), 20)]:
        m, n, P = rectangle(*roots)
        assert P == 8029*t**4 and m % t == 0 and 9*m*n % t**3 == 0
        Q = (-3*(m//t)**2, 9*m*n//t**3)
        assert Q[1]**2 == Q[0]**3 + A*Q[0]
        Qs.append(Q)
    print('edge-sharing marked points', Qs)
    for p, expected in [(11, [(4, 1), (4, 1)]), (47, [(28, 32), (28, 15)])]:
        order = 1 + sum((y*y - x**3 - A*x) % p == 0
                        for x in range(p) for y in range(p))
        assert order == p+1
        projected = [mul(A, (x % p, y % p), order//3, p) for x, y in Qs]
        assert projected == expected
        print('prime, group order, projections', p, order, projected)

    assert local_image_mod_256(-28, (2, 7)) == [-7, 1]
    assert local_image_mod_256(7, (7,)) == [1, 7]
    print('rank zero for y^2 = x^3 - 28x by two-isogeny descent')

    # The squared marked slopes for equal-size children have an odd prime valuation.
    for z, D, p in [(F(1), 9, 7), (F(47, 24), 27, 13)]:
        t4 = (1 + 3*(z/2)**2) / (12*D)
        assert t4.numerator % p == 0 and t4.numerator % (p*p) != 0

    if '--pari' in sys.argv:
        from cypari2 import Pari
        pari = Pari()
        z, D = F(47, 24), 27
        A = -576*D*z*z*(4+3*z*z)
        assert A*4**4 == -236742948
        bounds = pari.ellrank(pari.ellinit([-236742948, 0]))
        assert list(bounds[:2]) == [0, 0]
        print('PARI', pari('version()'), 'ellrank', bounds)


if __name__ == '__main__':
    main()

