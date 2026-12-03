"""Exact positive-cube and finite-field controls for common_sum_incidence.md."""

from fractions import Fraction
from math import isqrt


def add(p, q, modulus):
    if p is None or q is None:
        return q if p is None else p
    x, y = p
    u, v = q
    if x == u and (y + v) % modulus == 0:
        return None
    num, den = (3 * x**2, 2 * y) if x == u else (v - y, u - x)
    slope = num * pow(den, -1, modulus) % modulus
    xx = (slope**2 - x - u) % modulus
    return xx, (slope * (x - xx) - y) % modulus


def multiply(k, p, modulus):
    result = None
    while k:
        if k % 2:
            result = add(result, p, modulus)
        p = add(p, p, modulus)
        k //= 2
    return result


def eight_cube_control():
    roots = ((72, 678, 619), (178, 618, 675), (None, 115, 165))
    entries = [[543202659 if a is None else a**3 for a in row] for row in roots]
    total = sum(entries[0])
    assert total == 549215659 and 818**3 < total < 819**3
    assert all(sum(line) == total for line in [*entries, *zip(*entries)])
    assert len({v for row in entries for v in row}) == 9
    assert 815**3 < entries[2][0] < 816**3
    assert pow(entries[2][0], 10, 31) not in (0, 1)
    assert pow(total, 6, 19) not in (0, 1)
    assert 678**3 - 675**3 == 4118877
    primes = {(0, 1): (5, 41), (0, 2): (29, 17), (1, 1): (53, 17),
              (1, 2): (5, 41), (2, 0): (29, 17)}
    torsion_primes = {(0, 1): 19, (0, 2): 31, (1, 1): 19, (1, 2): 13, (2, 0): 13}
    for i in range(3):
        for j in range(3):
            t = total - entries[i][j]
            pairs = [[a for k, a in enumerate(roots[i]) if k != j],
                     [row[j] for k, row in enumerate(roots) if k != i]]
            pairs = [pair for pair in pairs if None not in pair]
            assert len(pairs) == (2 if (i, j) in primes else 1)
            assert all(a != b and a**3 + b**3 == t for a, b in pairs)
            if len(pairs) == 1:
                continue
            for k, p in enumerate(primes[i, j]):
                assert p % 3 == 2 and (6 * t) % p
                assert all(p % d for d in range(2, isqrt(p) + 1))
                for h, (a, b) in enumerate(pairs):
                    q = a**2 - a*b + b**2
                    pt = 12*q % p, 36*q*(a-b) % p
                    x, y = pt
                    assert (y**2 - x**3 + 432*t**2) % p == 0
                    half = multiply((p+1)//2, pt, p)
                    assert (half is not None) == (h == k)
            # A rational two-torsion point would make 432*t^2 a rational cube.
            p = torsion_primes[i, j]
            assert pow(432*t*t, (p-1)//3, p) not in (0, 1)
            print(f"cell {(i+1, j+1)}: T={t}, primes {primes[i, j]}")


def triple(a, b):
    t = a**3 + b**3
    x, y = Fraction(12*t, a+b), Fraction(36*t*(a-b), a+b)
    slope = 3*x*x/(2*y)
    x2 = slope**2 - 2*x
    y2 = slope*(x-x2) - y
    slope = (y2-y)/(x2-x)
    x3 = slope**2-x-x2
    y3 = slope*(x-x3)-y
    new = ((36*t+y3)/(6*x3), (36*t-y3)/(6*x3))
    assert sum(v**3 for v in new) == t and min(new) > 0
    return new


def tripling_control():
    first, second = triple(4, 5), triple(6, 5)
    assert len({4, 5, 6, *first, *second}) == 7
    for a in first:
        for b in second:
            h = 405 - a**3 - b**3
            witness = next(p for p in (7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97)
                           if h.denominator % p and
                           pow(h.numerator * pow(h.denominator, -1, p) % p,
                               (p-1)//3, p) not in (0, 1))
            print(f"405 - ({a})^3 - ({b})^3 is a noncube modulo {witness}")


if __name__ == "__main__":
    eight_cube_control()
    tripling_control()
