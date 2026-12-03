"""Exact norm/raw-Heron Bézout certificates for the existing ellipse.

Only polynomial arithmetic is used. Read the Heron value on the prescribed
additive value table after the physical cell permutation. The old ninth
integer filler occurs solely in the imported norm and determinant ledger.
"""

from math import lcm, prod

from sympy import Poly, QQ

from WholeSquareRarityCofactorBudget import bezout_constant, grid, n, norms


def main():
    x = [[grid[i][0]**3 + grid[0][j]**3 - grid[0][0]**3 for j in range(3)]
         for i in range(3)]
    m0 = [x[1][2], x[0][1], x[2][0]]
    m1 = [x[0][0], x[2][2], x[1][1]]
    a, b, c = [u*v for u, v in zip(m0, m1)]
    raw_discriminant = Poly((a+b-c)**2-4*a*b, n, domain=QQ)
    constants = [bezout_constant(q, raw_discriminant.as_expr()) for q in norms]
    assert len(constants) == 6 and all(c > 0 for c in constants)
    at_minus_one = prod(int(q.subs(n, -1)) for q in norms)
    assert at_minus_one > 0
    # The imported checker multiplies each integral identity out. Freezing
    # n at -1 modulo this extra factor preserves the old progression base.
    extra_modulus = lcm(*constants) * at_minus_one
    print(f"raw Heron polynomial degree: {raw_discriminant.degree()}")
    print("verified integral norm/raw-Heron identities: 6")
    print(f"identity constants in bits: {[c.bit_length() for c in constants]}")
    print(f"extra progression modulus: {extra_modulus.bit_length()} bits")


if __name__ == "__main__":
    main()
