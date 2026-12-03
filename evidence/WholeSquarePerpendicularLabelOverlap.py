"""Exact polynomial height checks on the existing μ=3/4 eight-cube fiber."""

from functools import reduce
from math import lcm
from sympy import Poly, QQ, ZZ, cancel, fraction, gcd, gcdex, nextprime, symbols


t, n = symbols('t n')


def projective_pair(num, den):
    num, den = fraction(cancel(num / den))
    pair = [Poly(f, n, domain=QQ) for f in (num, den)]
    scale = lcm(*(c.q for f in pair for c in f.all_coeffs()))
    return [Poly(f.as_expr() * scale, n, domain=ZZ) for f in pair]


def slope(a, b, c, d):
    L, M, N = a + d, b + c, b*d - a*c
    D = L**3 - M**3
    return projective_pair((c - b)*D + 3*L**2*N, (d - a)*D + 3*M**2*N)


def main():
    # Coefficient order is [constant, linear, quadratic]. 1184 clears the roots.
    data = [('a', 4, [-37, 118, -37]), ('b', 32, [197, 1018, 629]),
            ('c', 64, [-555, 2394, 1221]), ('d', 64, [291, 2838, -333]),
            ('u', 64, [-333, -714, 5955]), ('u2', 32, [-37, -314, 2987]),
            ('s', 2368, [118809, 42402, -20535]), ('s2', 1184, [59543, 20350, -1369])]
    cells = {key: sum(c*t**i for i, c in enumerate(cs)) / den for key, den, cs in data}
    a, b, c, d, u, u2, s, s2 = (cells[k] for k, _, _ in data)
    f = Poly(1184**3 * (u**3 + s**3 - a**3), t)
    assert f == Poly(1337320749354533*t**6 - 486811393011186*t**5
                     - 117675907324197*t**4 - 84321881134652*t**3
                     + 24747729560715*t**2 + 210375916609998*t + 210712070571029, t)
    print('eight roots at t = 1:', {key: expr.subs(t, 1) for key, expr in cells.items()})
    # 2368 rather than 1184 clears every root. The ninth polynomial has its own
    # stronger denominator identity; it is checked above independently.
    A = {key: Poly(cancel(2368*n**2*expr.subs(t, (n+1)/n)), n, domain=ZZ)
         for key, expr in cells.items()}
    rectangles = [('a', 'd', 'c', 'b'), ('a', 'u', 'c', 'u2'), ('a', 'd', 's', 's2'),
                  ('d', 'u', 'b', 'u2'), ('c', 'b', 's', 's2')]
    for keys in rectangles:
        corners = [A[key] for key in keys]
        assert reduce(gcd, corners).degree() == 0
        print('rectangle', ','.join(keys), 'degrees', [c.degree() for c in corners])
        a0, b0, c0, d0 = [p.as_expr() for p in corners]
        for pair in [(a0, b0, c0, d0), (a0, c0, b0, d0)]:
            P, Q = slope(*pair)
            assert gcd(P, Q).degree() == 0
            print('  slope degrees:', P.degree(), Q.degree(), 'resultant:', P.resultant(Q))
    for key in ('c', 'd'):
        L, M, G = gcdex(A['a'], A[key])
        assert G.is_one
        scale = lcm(*(x.q for q in (L, M) for x in q.all_coeffs()))
        print('Bezout for a and', key, [(q*scale).all_coeffs() for q in (L, M)], scale)
    print('integer polynomials a,c,d:', [A[key].all_coeffs() for key in ('a', 'c', 'd')])
    L, M, G = gcdex(f, f.diff())
    assert G.is_one
    scale = lcm(*(x.q for q in (L, M) for x in q.all_coeffs()))
    print('rational squarefree Bezout:', [(q*scale).all_coeffs() for q in (L, M)], scale)
    p = 2
    while True:
        reduced = Poly(f, modulus=p)
        if reduced.degree() == 6 and gcd(reduced, reduced.diff()).is_one:
            L, M, _ = gcdex(reduced, reduced.diff())
            print('squarefree reduction:', p, reduced.all_coeffs(),
                  L.all_coeffs(), M.all_coeffs())
            break
        p = nextprime(p)
    p = 7
    while int(f.eval(1)) % p in {j**3 % p for j in range(p)}:
        p = nextprime(p)
    print('noncube reduction at t = 1:', p, int(f.eval(1)) % p)
    p = 7
    while int(f.eval(0)) % p in {j**3 % p for j in range(p)}:
        p = nextprime(p)
    print('noncube reduction at t = 0:', p, int(f.eval(0)) % p)


if __name__ == "__main__":
    main()
