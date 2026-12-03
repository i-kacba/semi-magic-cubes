"""Reproduce the elliptic constructions starting from the source example."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from functools import cache
import subprocess

from complete import cube_root_floor, triples


SOURCE_PAIRS = ((72, 115), (165, 178), (618, 619))


def rational_sqrt(n):
    a, b = isqrt(n.numerator), isqrt(n.denominator)
    assert a * a == n.numerator and b * b == n.denominator
    return Fraction(a, b)


def three_pair_seed():
    gaps = [y - x for x, y in reversed(SOURCE_PAIRS)]
    t = [x + y for x, y in reversed(SOURCE_PAIRS)]
    k = gaps[1] * gaps[2]
    a, b = [k * (d**3 - 1) // 3 for d in gaps[1:]]
    x, y = Fraction(k * t[0]**2), Fraction(k * k * prod(t))
    assert y * y == x * (x - a) * (x - b)

    def other_intersection(x1, y1, x2, slope):
        x3 = slope * slope + a + b - x1 - x2
        y3 = slope * (x1 - x3) - y1
        assert y3 * y3 == x3 * (x3 - a) * (x3 - b)
        return x3, y3

    tangent = (3 * x * x - 2 * (a + b) * x + a * b) / (2 * y)
    x2, y2 = other_intersection(x, y, x, tangent)
    x3, _ = other_intersection(x, y, x2, (y2 - y) / (x2 - x))
    new_t = [rational_sqrt(x3 / k), rational_sqrt((x3 - a) / (k * gaps[1])),
             rational_sqrt((x3 - b) / (k * gaps[2]))]
    pairs = [((u - d) / 2, (u + d) / 2) for u, d in zip(new_t, gaps)]
    scale = lcm(*(root.denominator for pair in pairs for root in pair))
    integer_pairs = sorted(tuple(int(scale * root) for root in pair) for pair in pairs)
    assert all(0 < x < y for x, y in integer_pairs)
    assert len({y**3 - x**3 for x, y in integer_pairs}) == 1
    return integer_pairs


def secant_completion(pairs, i, j):
    x, y = map(Fraction, (pairs[i][0], pairs[j][0]))
    u, v = map(Fraction, (-pairs[j][1], -pairs[i][1]))
    difference = y**3 - x**3
    assert v**3 - u**3 == difference
    slope = (v - y) / (u - x)
    intercept = y - slope * x
    z = -3 * slope**2 * intercept / (slope**3 - 1) - x - u
    w = slope * z + intercept
    if z < 0 and w < 0:
        z, w = -w, -z
    assert w**3 - z**3 == difference

    k = 3 - i - j
    shift = z**3 - x**3
    end = {i: z**3, j: w**3, k: pairs[k][0]**3 + shift}
    grid = tuple((a**3, b**3, end[row]) for row, (a, b) in enumerate(pairs))
    common_shift = pairs[0][1]**3 - pairs[0][0]**3
    assert all(b - a == common_shift and c - a == shift for a, b, c in grid)
    assert len({value for row in grid for value in row}) == 9
    assert min(value for row in grid for value in row) > 0
    return z, w, end[k], grid


@cache
def factor(n):
    line = subprocess.check_output(['factor', str(n)], text=True, timeout=35)
    factors = tuple(map(int, line.split(':', 1)[1].split()))
    assert prod(factors) == n
    return factors


@cache
def certify_prime(n):
    if n == 2:
        return
    assert n > 2 and n % 2
    for q in set(factor(n - 1)):
        certify_prime(q)
        assert any(pow(a, n - 1, n) == 1 and gcd(pow(a, (n - 1)//q, n) - 1, n) == 1
                   for a in range(2, min(256, n))), n


def fixed_integer_translates(pairs):
    x, y, z = (a for a, _ in pairs)
    short_gap, long_gap = y**3 - x**3, z**3 - x**3
    factors = factor(y - x) + factor(y*y + x*y + x*x)
    divisors = {1}
    for p in factors:
        certify_prime(p)
        divisors |= {value * p for value in divisors}
    delta_max = cube_root_floor(short_gap - 1)
    deltas = (d for d in sorted(divisors) if d <= delta_max)
    translated = sorted(triples(short_gap, long_gap, deltas))
    expected = sorted(tuple(pairs[row][col]**3 for row in range(3)) for col in range(2))
    assert all(t in translated for t in expected)
    print(f'fixed integer translates: {len(translated)} ({len(divisors)} certified divisors)')
    if translated != expected:
        print('additional integer translates:', [t for t in translated if t not in expected])


def main():
    for label, pairs in [('source', SOURCE_PAIRS), ('3P', three_pair_seed())]:
        print(label, 'pairs', pairs, flush=True)
        for i, j in combinations(range(3), 2):
            z, w, missing, _ = secant_completion(pairs, i, j)
            rational_cube = (cube_root_floor(missing.numerator)**3 == missing.numerator
                             and cube_root_floor(missing.denominator)**3 == missing.denominator)
            if label == 'source' and i == 0 and j == 1:
                print('integral alternative', z, w, 'missing', missing)
            print('secant pair', (i, j), 'missing cube', rational_cube)
        fixed_integer_translates(pairs)


if __name__ == '__main__':
    main()
