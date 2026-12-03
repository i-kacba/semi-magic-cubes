#!/usr/bin/env python3
"""Rational points on the genus-4 ellipse fibers of Euler's plane.

On the ellipse p^2 + 3q^2 = mu, Euler's rectangle is linear in (p, q); with new row
eps1 (M0 - M1) and new column eps2 (M0' - M1') (eps = +-1) every cell is a quadratic polynomial
in the conic parameter t and the ninth value N(t) = c F(t) is a sextic (witness_search_triple_contact.py,
bundle C).  For t = m/n in lowest terms, N(t) is a rational cube iff V(m, n) = c1 c2^2 F_h(m, n)
is a cube (c = c1/c2, F_h the homogenized integer sextic; n^6 is a cube).

For every mu = x^2 + 3 y^2 with x, y of height <= --mu-height (one canonical parametrization per
mu, so every rational point of the Euler plane lies in exactly one fiber and no grid repeats) and
each of the four sign choices, the script sieves all coprime t = m/n with 1 <= n <= --n-max and
|m| <= 3 n modulo primes p = 1 (mod 3), then checks survivors exactly: V a cube, the grid at t
additive with nine distinct cubes, and all nine roots positive.

The box is every point of P^1(Q) of height <= --n-max: t = m/n with |m| <= n-max, 1 <= n <= n-max,
gcd 1, plus t = oo.  --control replaces the sextic by a perfect cube and asserts that every point
survives the sieve.

Run:  /tmp/wss-venv/bin/python -B witness_search_triple_contact_sieve.py --mu-height 6 --n-max 500
"""

import argparse
import json
import math
import sys
import time
from fractions import Fraction

import numpy as np

import witness_search_parametric as wp
import witness_search_triple_contact as tc

pari = wp.pari
PRIMES = [p for p in range(10007, 200000, 2)
          if p % 3 == 1 and all(p % q for q in range(3, int(p ** 0.5) + 1, 2))][:36]
CUBES = {p: np.zeros(p, dtype=bool) for p in PRIMES}
for p in PRIMES:
    r = np.arange(p, dtype=np.int64)
    CUBES[p][(r * r % p) * r % p] = True
SIGNS = [((1, -1), (1, -1)), ((1, -1), (-1, 1)), ((-1, 1), (1, -1)), ((-1, 1), (-1, 1))]


def icbrt(n):
    """Floor of the real cube root of an integer (Newton's method from above)."""
    if n < 0:
        return -icbrt(-n)
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x


def mus(height):
    out = {}
    for R in range(1, height + 1):
        for X in range(0, 2 * R + 1):
            for Y in range(0, 2 * R + 1):
                mu = Fraction(X, R) ** 2 + 3 * Fraction(Y, R) ** 2
                if mu and max(mu.numerator, mu.denominator) <= 10 ** 6:
                    out.setdefault(mu, (X, Y, R))
    return sorted(out, key=lambda m: (max(m.numerator, m.denominator), m))


def fiber(mu, row, col):
    fam = tc.conic_family("C", pari(mu.numerator) / mu.denominator)
    if fam is None:
        return None
    a, b, c, d = fam
    D, H = c ** 3 - a ** 3, d ** 3 - a ** 3
    M0, M1 = wp.to_w(D, a, c), wp.to_w(D, d, b)
    N0, N1 = wp.to_w(H, a, d), wp.to_w(H, c, b)
    P = wp.add(wp.mul(M0, row[0]), wp.mul(M1, row[1]))
    Q = wp.add(wp.mul(N0, col[0]), wp.mul(N1, col[1]))
    if P is None or Q is None or P[0] == 0 or Q[0] == 0:
        return None
    u, u2 = wp.from_w(D, P)
    s, s2 = wp.from_w(H, Q)
    N = u ** 3 + s ** 3 - a ** 3
    cells = [a, c, s, d, b, s2, u, u2]
    if any(pari.poldegree(pari.denominator(f), "t") > 0 for f in cells + [N]):
        return None
    if int(pari.poldegree(N, "t")) != 6:
        return None
    cont = pari.content(N)
    F = N / cont
    c1, c2 = int(pari.numerator(cont)), int(pari.denominator(cont))
    fc = [int(pari.polcoef(F, i, "t")) for i in range(7)]
    return {"cells": cells, "N": N, "K": c1 * c2 * c2, "F": fc}


def sieve(fib, n_max):
    K, fc = fib["K"], fib["F"]
    survivors = []
    tested = 0
    ms = np.arange(-n_max, n_max + 1, dtype=np.int64)
    for n0 in range(0, n_max + 1, 64):
        ns = np.arange(n0, min(n0 + 64, n_max + 1), dtype=np.int64)
        N_, M_ = np.meshgrid(ns, ms, indexing="ij")
        # every point of P^1(Q) of height <= n_max once: t = m/n with n >= 1, and t = oo = (1, 0)
        keep = (np.gcd(M_, N_) == 1) & ((N_ >= 1) | (M_ == 1))
        m, n = M_[keep], N_[keep]
        tested += m.size
        for p in PRIMES:
            if m.size == 0:
                break
            mp, np_ = m % p, n % p
            acc = np.full(m.shape, fc[6] % p, dtype=np.int64)
            pw = np.ones(m.shape, dtype=np.int64)
            for i in range(5, -1, -1):
                pw = pw * np_ % p
                acc = (acc * mp + (fc[i] % p) * pw) % p
            v = acc * (K % p) % p
            ok = CUBES[p][v]
            m, n = m[ok], n[ok]
        survivors.extend(zip(m.tolist(), n.tolist()))
    return tested, survivors


def check(fib, m, n):
    V = fib["K"] * sum(c * m ** i * n ** (6 - i) for i, c in enumerate(fib["F"]))
    if icbrt(V) ** 3 != V:
        return None
    if n == 0:
        # t = oo: the homogeneous cells of degree 2 take their t^2 coefficients, N its t^6 one
        vals = [Fraction(int(pari.numerator(x)), int(pari.denominator(x)))
                for x in (pari.polcoef(f, 2, "t") for f in fib["cells"])]
        Nv = pari.polcoef(fib["N"], 6, "t")
    else:
        t = pari(m) / n
        vals = [Fraction(int(pari.numerator(x)), int(pari.denominator(x)))
                for x in (pari.subst(f, "t", t) for f in fib["cells"])]
        Nv = pari.subst(fib["N"], "t", t)
    Nq = Fraction(int(pari.numerator(Nv)), int(pari.denominator(Nv)))
    a, c, s, d, b, s2, u, u2 = vals
    z = Fraction(icbrt(Nq.numerator), icbrt(Nq.denominator)) if Nq >= 0 else \
        -Fraction(icbrt(-Nq.numerator), icbrt(Nq.denominator))
    grid = [[a, c, s], [d, b, s2], [u, u2, z]]
    additive = all(grid[i][j] ** 3 + grid[0][0] ** 3 == grid[i][0] ** 3 + grid[0][j] ** 3
                   for i in range(3) for j in range(3))
    cubes = [x ** 3 for row in grid for x in row]
    return {"t": f"{m}/{n}" if n else "oo", "grid": [[str(x) for x in row] for row in grid], "additive": additive,
            "distinct": len(set(cubes)) == 9, "positive": all(x > 0 for row in grid for x in row)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mu-height", type=int, default=4)
    ap.add_argument("--n-max", type=int, default=300)
    ap.add_argument("--mu", help="single mu, e.g. 3/4")
    ap.add_argument("--shard", default="0/1")
    ap.add_argument("--control", action="store_true")
    ap.add_argument("--exclude-jsonl", nargs="*", default=[],
                    help="skip (mu, row, col) fibers already recorded in these output files (resume)")
    args = ap.parse_args()
    done = set()
    for path in args.exclude_jsonl:
        with open(path) as handle:
            for line in handle:
                if line.startswith("{"):
                    r = json.loads(line)
                    done.add((r["mu"], tuple(r["row"]), tuple(r["col"])))
    if args.control:
        fib = {"K": 8, "F": [1, 3, 6, 7, 6, 3, 1]}  # 8 (t^2 + t + 1)^3
        tested, surv = sieve(fib, args.n_max)
        assert len(surv) == tested, (len(surv), tested)
        fib = {"K": 1, "F": [5, -3, 0, 7, 1, 0, 2]}
        tested2, surv2 = sieve(fib, args.n_max)
        print(json.dumps({"control_cube": [tested, len(surv)], "control_random": [tested2, len(surv2)]}))
        return
    k, mm = map(int, args.shard.split("/"))
    mlist = [Fraction(args.mu)] if args.mu else mus(args.mu_height)
    for mu in mlist[k::mm]:
        for row, col in SIGNS:
            if (str(mu), row, col) in done:
                continue
            t0 = time.time()
            fib = fiber(mu, row, col)
            if fib is None:
                print(json.dumps({"mu": str(mu), "row": row, "col": col, "skip": True}), flush=True)
                continue
            tested, surv = sieve(fib, args.n_max)
            hits = [h for h in (check(fib, m, n) for m, n in surv) if h]
            for h in hits:
                if h["distinct"] and h["positive"] and h["additive"]:
                    print(json.dumps({"ALERT": "nine-cube witness", "mu": str(mu), **h}),
                          file=sys.stderr, flush=True)
            print(json.dumps({"mu": str(mu), "row": row, "col": col, "tested": tested,
                              "survivors": len(surv), "hits": hits,
                              "seconds": round(time.time() - t0, 2)}), flush=True)


if __name__ == "__main__":
    main()
