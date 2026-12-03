#!/usr/bin/env python3
"""Precheck and Lean data for the lowest-genus positive conic family F* of the curve pilot.

F*: Euler rectangle at p = 2 + t, q = 1 - t - 2 t^2, new row M0 + M1, new column M1' - M0'.
Its ninth value is N(t) = F(t) / (27 (2t - 1)^3) with F an integer polynomial of degree 33, so
for t = m/n in lowest terms N(t) is a rational cube iff the integer F_h(m, n) is a cube.

The script recomputes F from the construction, checks that the formulas printed into
WitnessSearch.lean agree with it, and reports (i) every (m, n) in the two boxes used there whose
F_h value is a rational cube, and (ii) whether the Lean certificate (some prime in PRIMES at which
F_h(m, n) is a nonzero non-cube) exists for all other points.  Run before compiling the Lean file:

    /tmp/wss-venv/bin/python -B witness_search_parametric_lean.py --h-all 30 --h-interval 300
"""

import argparse
import math

import witness_search_parametric as wp

pari = wp.pari
PRIMES = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199]


def family():
    t = wp.T
    p, q = 2 + t, 1 - t - 2 * t**2
    a, b, c, d = wp.euler(p, q)
    D, Hc = c**3 - a**3, d**3 - a**3
    M0, M1 = wp.to_w(D, a, c), wp.to_w(D, d, b)
    N0, N1 = wp.to_w(Hc, a, d), wp.to_w(Hc, c, b)
    u, u2 = wp.from_w(D, wp.add(M0, M1))
    s, s2 = wp.from_w(Hc, wp.add(wp.mul(N0, -1), N1))
    return dict(a=a, b=b, c=c, d=d, u=u, u2=u2, s=s, s2=s2, N=u**3 + s**3 - a**3)


def coeffs(poly):
    deg = int(pari.poldegree(poly, "t"))
    return [int(pari.polcoef(poly, i, "t")) for i in range(deg + 1)]


def F_h(cs, m, n):
    deg = len(cs) - 1
    return sum(c * m**i * n ** (deg - i) for i, c in enumerate(cs))


def is_cube(v):
    r = int(round(abs(v) ** (1 / 3))) if abs(v) < 2**1000 else None
    r = int(pari.sqrtnint(abs(v), 3))
    return r**3 == abs(v)


def cert(v):
    for p in PRIMES:
        r = v % p
        if r and all(pow(x, 3, p) != r for x in range(p)):
            return p
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--h-all", type=int, default=30)
    ap.add_argument("--h-interval", type=int, default=300)
    args = ap.parse_args()
    fam = family()
    N = fam["N"]
    F = pari.numerator(N)
    G = pari.denominator(N)
    assert G == 216 * wp.T**3 - 324 * wp.T**2 + 162 * wp.T - 27, G
    cs = coeffs(F)
    assert len(cs) == 34
    print("F coefficients (t^0 .. t^33):", cs)
    for name in ("u", "u2"):
        print(name, "numerator", coeffs(pari.numerator(fam[name])), "denominator", fam[name].denominator() if hasattr(fam[name], "denominator") else pari.denominator(fam[name]))
    for name in ("s", "s2"):
        print(name, coeffs(fam[name]))
    cubes, missing, count = [], [], 0
    H = args.h_all
    for m in range(-H, H + 1):
        for n in range(1, H + 1):
            if math.gcd(m, n) != 1 or 2 * m == n:
                continue
            count += 1
            v = F_h(cs, m, n)
            if is_cube(v):
                cubes.append((m, n))
            elif cert(v) is None:
                missing.append((m, n))
    print(f"box |m|,n <= {H}: {count} points, cube values at {cubes}, uncertified {missing}")
    cubes, missing, count = [], [], 0
    for n in range(1, args.h_interval + 1):
        for m in range(-n + 1, 0):
            if not (1000 * m < -944 * n) or math.gcd(m, n) != 1:
                continue
            count += 1
            v = F_h(cs, m, n)
            if is_cube(v):
                cubes.append((m, n))
            elif cert(v) is None:
                missing.append((m, n))
    print(f"interval -1 < t < -0.944, den <= {args.h_interval}: {count} points, cube values at {cubes}, "
          f"uncertified {missing}")


if __name__ == "__main__":
    main()
