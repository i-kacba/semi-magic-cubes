#!/usr/bin/env python3
"""Check all residues of the infinity-anchor Möbius contact system."""
import warnings

from sympy import Poly, factor_list, symbols
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)

PRIME = 31
w_symbol = symbols("w")
expected = {
    7: [(1, 3, 15), (1, 9), (1, 20)],
    28: [(1, 11), (1, 21, 5, 13)],
    29: [(1, 1, 21, 5, 21)],
}


def squarefree(polynomial, x):
    """Euclidean remainders over the field of the chosen quartic factor."""
    left, right = polynomial, polynomial.diff(x)
    while right:
        remainder = left
        while remainder and remainder.degree() >= right.degree():
            remainder -= (x ** (remainder.degree() - right.degree()) * right) * (
                remainder.LC / right.LC
            )
        left, right = right, remainder
    return left.degree() == 0


roots = [s for s in range(PRIME) if (17 * s**3 - 3 * s**2 + 3 * s - 1) % PRIME == 0]
assert roots == list(expected)
for s in roots:
    h = 3 * s * s % PRIME
    a = (4 + 3 * w_symbol) * pow(8, -1, PRIME)
    b = (2 + w_symbol) * pow(2, -1, PRIME)
    c = b*b + 2*a*w_symbol - 2*a*b
    equation = Poly(
        4*h*((1+h)*c - a*a*w_symbol**2) - ((1+h)*(2*b-a)-2*a*w_symbol)**2,
        w_symbol, modulus=PRIME,
    )
    assert equation.degree() == 4
    factors = factor_list(equation)[1]
    check = Poly(1, w_symbol, modulus=PRIME)
    found = []
    for factor, exponent in factors:
        assert exponent == 1 and factor.is_irreducible
        factor = factor.monic()
        check *= factor
        found.append(tuple(int(coefficient) % PRIME for coefficient in factor.all_coeffs()))
        field = MonogenicFiniteExtension(factor)
        w = field.generator
        assert field(h) != 0 and field(1+h) != 0
        a = (field(4)+field(3)*w)*field(pow(8, -1, PRIME))
        b = (field(2)+w)*field(pow(2, -1, PRIME))
        scale = a*a/field(1+h)
        assert scale != 0
        beta = (a*(2*b-a)/(2*scale)-w)/field(h)
        assert beta != w
        _, x = ring("x", field)
        t = x**3 * scale
        u = (x + beta) * field(s)
        v = x + w
        polynomial = (
            (17*t**3+129*t**2+69*t+1)*u**3 - 3*(t-1)**3*u**2*v
            + (3*t**3+27*t**2-9*t-21)*u*v**2 - (t-1)**3*v**3
        )
        assert polynomial.degree() == 11 and squarefree(polynomial, x)
        print(f"s={s}, factor={found[-1]}, degree=11, gcd(P,P')=1")
    assert check == equation.monic() and sorted(found) == sorted(expected[s])
