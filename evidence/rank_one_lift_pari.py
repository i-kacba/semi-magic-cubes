"""PARI evidence for the class (7,49,7) covers: ranks, Frobenius splitting and point searches.

Needs cypari2 (pip install cypari2, which bundles PARI). Run from the repository root:

    python3 -B rank_one_lift_pari.py [height]

Curves (see rank_one_lift.py for the exact derivations):
  E    : Y^2 = X^3 - 432 K^2, the Jacobian of E_XYZ and of the quadratic lift
  D2   : h^2 = -3 Q(w^3)        (w^3 = (Z-X)/(Y-X))
  D3   : h^2 = -3 Q(1 + 7v^3)   (7v^3 = (Z-Y)/(Y-X))
  D5   : h^2 = -3 Q(49m^3/(49m^3-1)) (49m^3 = U (U-1)^2), cleared of denominators
  D13  : Y^2 = 456^3 K W^9 - 432 (the W-cube condition 7x = cube)
"""

import math
import sys
from fractions import Fraction as Fr

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
p, q, K = 152551, 8727992, 606653841157
pari(f"p={p}; q={q}; K={K}; Qu(U) = (p*U^2-q)^2 - 4*p*q*U*(U-1)^2;")
CURVES = {
    "D2": "-3*Qu(x^3)",
    "D3": "-3*Qu(1+7*x^3)",
    "D5": "-3*numerator(Qu(49*x^3/(49*x^3-1)))",
    "D13": "456^3*K*x^9 - 432",
}
BAD = 6 * p * q * (q - p) * K


def good_primes(lo, hi):
    return [l for l in range(lo, hi) if pari.isprime(l) and BAD % l]


def rank_of_E():
    r = pari("ellrank(ellinit([0, -432*K^2]))")
    print("E: Y^2 = X^3 - 432K^2 rank bounds", r[0], r[1])


def prym(curve, ell):
    cp = pari(f"hyperellcharpoly(Mod(1,{ell})*({CURVES[curve]}))")
    ap = pari(f"ellap(ellinit([0,-432*K^2]),{ell})")
    quo, rem = pari(f"divrem({cp}, x^2 - ({ap})*x + {ell})")
    assert rem == 0, (curve, ell)
    return quo


def frobenius():
    for curve in ("D2", "D3", "D5"):
        simple = [l for l in good_primes(5, 200) if pari.polisirreducible(prym(curve, l))]
        print(curve, ": E divides J at all good primes < 200; Prym (dim 4) charpoly irreducible at", simple[:8])
    vanish, cyclo = [], []
    for l in good_primes(5, 400):
        poly = prym("D13", l)
        roots = pari.polroots(poly)
        s1, s2 = (round(float(sum(r**j for r in roots).real())) for j in (1, 2))
        if l % 3 == 1:
            if l % 9 in (4, 7):
                assert s1 == s2 == 0
                vanish.append(l)
            else:
                assert pari.polredabs(poly) == pari("x^6 - x^3 + 1")
                cyclo.append(l)
    print("D13: Prym (dim 3) traces of Frob and Frob^2 vanish at l = 4,7 mod 9:", vanish[:8])
    print("     at l = 1 mod 9 the Prym charpoly defines Q(zeta_9):", cyclo)


def searches(height):
    for curve, f in CURVES.items():
        pts = pari(f"hyperellratpoints({f}, {height})")
        print(curve, "rational points with naive height <=", height, ":", sorted({str(P[0]) for P in pts}))


def height_growth():
    E = pari("ellinit([0,784])")
    hhat = float(pari.ellheight(E, [-7, 21]))
    for n in (10, 20, 40):
        y = Fr(str(pari.ellmul(E, [-7, 21], n)[1]))
        U = Fr(7) / ((y / 4 + 7) / 2)
        logH = math.log(max(abs(U.numerator), abs(U.denominator)))
        print(f"E_D: n={n} log H(U(nP))/n^2 = {logH / n**2:.6f}  (1.5*hhat(P) = {1.5 * hhat:.6f})")
    print(f"asymptotic estimate at the first possible |n| = 65519: log H(U) about {1.5 * hhat * 65519**2:.3e}")


def main():
    height = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
    rank_of_E()
    frobenius()
    searches(height)
    height_growth()


if __name__ == "__main__":
    main()
