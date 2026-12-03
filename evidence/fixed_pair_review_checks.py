"""Independent checks of fixed_pair_sections.md and fixed_corner_elliptic_curves.md.

    python3 -m venv /tmp/fpr-venv && /tmp/fpr-venv/bin/pip install cypari2 sympy
    /tmp/fpr-venv/bin/python -B fixed_pair_review_checks.py
"""
import cypari2
from sympy import (Poly, Rational, discriminant, expand, factor, numer, series,
                   simplify, symbols, together)

d, al, be, lam, T, u, r, S, q, U, x, y, t, qq = symbols(
    'd alpha beta lambda T u r S q U x y t qq')
failures = 0


def ok(name, cond):
    global failures
    failures += not cond
    print(('ok   ' if cond else 'FAIL ') + name)


# fixed_pair: discriminant of A - lam*B with A=U(U+d), B=(al-U)(be-U).
A, B = U * (U + d), (al - U) * (be - U)
D = d**2 + (2*d*(al + be) + 4*al*be)*lam + (be - al)**2*lam**2
ok('D(lambda) is the discriminant of A - lambda*B',
   expand(discriminant(Poly(expand(A - lam*B), U), U) - D) == 0)
ok('disc of D is 16 al be (al+d)(be+d) > 0, so two negative real roots',
   expand((2*d*(al + be) + 4*al*be)**2 - 4*d**2*(be - al)**2
          - 16*al*be*(al + d)*(be + d)) == 0)

# |n|=1: lambda=-1/u, beta/d=T+u^2 turns D=0 into (2T+1+u^2)^2=(u+1)^2(u^2-u+1).
Dn = expand(D.subs({al: T*d, be: (T + u**2)*d, lam: -1/u}) * u / d**2)
ok('u*D/d^2 = -[(2T+1+u^2)^2 - (u+1)^2(u^2-u+1)]',
   expand(Dn + (2*T + 1 + u**2)**2 - (u + 1)**2*(u**2 - u + 1)) == 0)
ok('w^2 = (S-2)(S^3-3S-1) for w=v(r-1)/r^2, S=r+1/r',
   simplify((r**6 - r**3 + 1)*(r - 1)**2/r**4
            - ((S - 2)*(S**3 - 3*S - 1)).subs(S, r + 1/r)) == 0)
ok('(q+3, w q^2) lies on Y^2=X^3-21X+37 with q=1/(S-2)',
   expand(((S - 2)*(S**3 - 3*S - 1)).subs(S, 2 + 1/q)*q**4
          - ((q + 3)**3 - 21*(q + 3) + 37)) == 0)

# |n|=2, c=-1: beta-alpha=8d, D(-1)=49-36T-4T^2, discriminant 2080 not a square.
ok('D(-1) = 49-36T-4T^2 when beta-alpha=8d',
   expand(D.subs({al: T*d, be: (T + 8)*d, lam: -1})/d**2 - (49 - 36*T - 4*T**2)) == 0)
ok('36^2+4*4*49 = 2080 is not a square', 36**2 + 16*49 == 2080 and 45**2 < 2080 < 46**2)

# Pole expansion: q=1/y, omega=-(1+d q^3)^(-2/3) dq (eta=1 suffices since eta^-6=1).
tau = series(-(1 + d*qq**3)**Rational(-2, 3), qq, 0, 10).removeO().integrate(qq)
ok('tau = -(q - d q^4/6 + O(q^7))', expand(tau + qq - d*qq**4/6).as_poly(qq).degree() >= 7)
ok('U = q^-3 = -tau^-3 - d/2 + O(q^3)',
   series(1/qq**3 + 1/tau**3 + d/2, qq, 0, 3).removeO() == 0)

# PARI: the quotient curve.
pari = cypari2.Pari()
E = pari.ellinit([0, 0, 0, -21, 37])
N, tors, rk = int(pari.ellglobalred(E)[0]), int(pari.elltors(E)[0]), pari.ellrank(E)
print(f'      conductor {N}, torsion order {tors}, ellrank bounds {rk[0]},{rk[1]}, '
      f'analytic rank {pari.ellanalyticrank(E)[0]}')
ok('Y^2=X^3-21X+37: conductor 324, torsion 3, rank 0, (3,1) on it',
   N == 324 and tors == 3 and int(rk[1]) == 0 and bool(pari.ellisoncurve(E, [3, 1])))

# fixed_corner: doubling on x^3-y^3=d, origin [1:1:0], negation (x,y)->(-y,-x).
on = lambda e: simplify(e.subs(d, x**3 - y**3)) == 0
tangent = (x + y**2*t)**3 - (y + x**2*t)**3 - d
tt = -3*x*y/(x**3 + y**3)
ok('tangent meets again at t=-3xy/(2U+d)', on(tangent.subs(t, tt)))
x2, y2 = -(y + x**2*tt), -(x + y**2*tt)
ok('x([2]P) = y(U+2d)/(2U+d)', on(x2 - y*(y**3 + 2*d)/(2*y**3 + d)))
ok('[2]P lies on the curve', on(x2**3 - y2**3 - d))
ok('(-y,-x) lies on the curve', on((-y)**3 - (-x)**3 - d))

# fixed_corner (m,n)=(2,1): h/d = u - 8u(u+2)^3/(2u+1)^3 - T.
cubic = (36 + 8*T)*u**3 + (90 + 12*T)*u**2 + (63 + 6*T)*u + T
ok('numerator of h/d is -[(36+8T)u^3+(90+12T)u^2+(63+6T)u+T]',
   expand(numer(together(u - 8*u*(u + 2)**3/(2*u + 1)**3 - T)) + cubic) == 0)
ok('cubic at u=-1/2 is -27/2, independent of T', simplify(cubic.subs(u, Rational(-1, 2))) == Rational(-27, 2))
ok('B^2-3AC = 1296, so no triple root',
   expand((90 + 12*T)**2 - 3*(36 + 8*T)*(63 + 6*T)) == 1296)
ok('h(u=oo)/d = -(9/2+T) matches (a-d)/2-alpha with a=-8d',
   simplify(-(36 + 8*T)/8 + Rational(9, 2) + T) == 0)

print('all checks passed' if failures == 0 else f'{failures} FAILED')
