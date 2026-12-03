"""Certify thirty forced denominator primes and their coefficient bound."""

from fractions import Fraction
from math import isqrt, prod

from large_cover_formal import MODULUS, kernel_parameter
from large_cover_lattice import crt_basis, dot, lll, shortest_sup
from large_cover_saturation import BASIS, height_bounds
from large_cover_sieve import K, P, Q, exponent, finite_points


PRIMES = (
    73, 127, 157, 199, 211, 241, 271, 307, 349, 739, 757, 919, 997,
    1657, 2179, 2251, 2269, 2953, 4057, 4129, 5419, 6421, 8011,
    8221, 8893, 9241, 12097, 24571, 27541, 35533,
)


def coefficient_row(p):
    assert all(p % d for d in range(2, isqrt(p) + 1))
    assert (6 * K * P * Q * (Q - P)) % p
    assert MODULUS % exponent(finite_points(K, p), p) == 0
    ratio = Q * pow(P, -1, p) % p
    discriminant = (ratio**2 - ratio + 1) % p
    assert discriminant and p % 3 == 1
    target = 3 * P * pow(discriminant, -1, p) % p
    assert pow(target, (p - 1) // 3, p) != 1

    x, y = BASIS[0]
    for value in (x, y + 4 * K):
        assert value.numerator % p and value.denominator % p
    parameters = [kernel_parameter(point, p) for point in BASIS]
    assert all(MODULUS % order == 0 and t % p == 0 for order, t in parameters)
    row = [(MODULUS // order) * (t // p) % p**2 for order, t in parameters]
    assert row[0] % p
    return row


def main():
    assert len(PRIMES) == len(set(PRIMES)) == 30
    conditions = [(p, coefficient_row(p)) for p in PRIMES]
    print("prime factors of the denominator", PRIMES)
    print("denominator product", prod(PRIMES))
    basis, mu, norms = lll(crt_basis(conditions))
    assert prod(norms) == prod(PRIMES)**4
    assert all(dot(vector, row) % p**2 == 0 for vector in basis for p, row in conditions)
    radius = min(max(map(abs, vector)) for vector in basis)
    size, vector, checked = shortest_sup(basis, mu, norms, radius + 1)
    assert vector is not None
    print("minimum sup norm", size, "attained by", vector)
    print("enumerated vectors", checked)
    coefficient_bound = MODULUS * size
    print("coefficient bound", coefficient_bound)

    lower, upper = height_bounds()
    # The determinant lower bound and AM--GM on the other four eigenvalues.
    smallest_eigenvalue = lower**5 / (8 * (sum(upper) / 4)**4)
    assert smallest_eigenvalue > Fraction(1, 250) and upper[0] < 4
    assert smallest_eigenvalue * coefficient_bound**2 > (17 * 10**40)**2
    # Apply the triangle inequality to the height norm, then convert to log H.
    log2_upper = Fraction(694, 1000)
    log_b_upper = (16 * K**2).bit_length() * log2_upper
    assert (2 * log_b_upper + 4 * log2_upper) / 6 + Fraction(8, 1000) < 20
    assert (17 * 10**40 - 2)**2 > Fraction(8 * 10**82, 3) + 20
    print("logarithmic projective height of any positive lift exceeds", 8 * 10**82)


if __name__ == "__main__":
    main()
