#!/usr/bin/env python3
"""Orders of both mixed Jacobians for the separated gap-7 control."""

from math import gcd

import numpy as np


def points(p, n, marks):
    """Count over F_(p^n) using polynomial and quadratic tower bases."""
    if p % 3 == 2 and n % 2:
        return [p ** n + 1] * 2
    square_residues = {i * i % p for i in range(p)}
    d = next(i for i in range(p) if i not in square_residues)

    def mul2(x, y):
        a, b = x
        c, e = y
        return (a * c + d * b * e) % p, (a * e + b * c) % p

    def norm2(a, b):
        return (a * a - d * b * b) % p

    e = next((a, b) for a in range(p) for b in range(p)
             if norm2(a, b) not in square_residues)

    def mul4(x, y):
        a, b = x[:2], x[2:]
        c, h = y[:2], y[2:]
        ac = mul2(a, c)
        ebh = mul2(e, mul2(b, h))
        ah = mul2(a, h)
        bc = mul2(b, c)
        return tuple((l + r) % p for l, r in zip(ac + ah, ebh + bc))

    def mul1(x, y):
        return (x[0] * y[0] % p,)

    def mul3(x, y):
        a, b, c = x
        h, i, j = y
        return ((a * h + noncube * (b * j + c * i)) % p,
                (a * i + b * h + noncube * c * j) % p,
                (a * j + b * i + c * h) % p)

    if n == 3:
        cube_residues = {i ** 3 % p for i in range(p)}
        noncube = next(i for i in range(p) if i not in cube_residues)
    mul = {1: mul1, 2: mul2, 3: mul3, 4: mul4}[n]
    powers = tuple(p ** i for i in range(n))

    def coordinates(lo, hi):
        values = np.arange(lo, hi, dtype=np.int64)
        return tuple(values // power % p for power in powers)

    def encode(x):
        return sum(power * value for power, value in zip(powers, x))

    size = p ** n
    step = 65_536
    cubes = np.zeros(size, dtype=np.int8)
    for lo in range(0, size, step):
        x = coordinates(lo, min(lo + step, size))
        cubes[encode(mul(mul(x, x), x))] = 3
    cubes[0] = 1

    totals = [1, 1]  # The single rational branch point over infinity.
    for lo in range(0, size, step):
        x = coordinates(lo, min(lo + step, size))

        def subtract(a):
            return ((x[0] - a) % p,) + x[1:]

        f = mul(x, subtract(7))
        g = mul(mul(subtract(marks[0]), subtract(marks[1])), subtract(marks[2]))
        plus = mul(f, g)
        minus = mul(plus, g)
        totals[0] += int(cubes[encode(plus)].sum())
        totals[1] += int(cubes[encode(minus)].sum())
    return totals


def order(p, counts):
    coefficients = [1]
    for k in range(1, 5):
        delta = sum((counts[j - 1] - 1 - p ** j) * coefficients[k - j]
                    for j in range(1, k + 1))
        assert delta % k == 0
        coefficients.append(delta // k)
    return sum(coefficients) + sum(p ** (4 - i) * coefficients[i] for i in range(4))


if __name__ == "__main__":
    limits = [0, 0]
    for p in (41, 47, 67):
        marks = [(num * pow(den, -1, p)) ** 3 % p
                 for num, den in ((1265, 183), (2, 1), (73, 38))]
        assert len(set(marks + [0, 7])) == 5
        counts = [points(p, n, marks) for n in range(1, 5)]
        orders = [order(p, count) for count in zip(*counts)]
        limits = [gcd(g, n) for g, n in zip(limits, orders)]
        print(p, marks, counts, orders, limits, flush=True)
    assert limits == [81, 81]
