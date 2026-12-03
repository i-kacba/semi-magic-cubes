#!/usr/bin/env python3
"""Local (mod l) obstructions for the positive conic/cubic families of the curve pilot.

For a family with ninth value N(t) = c * F(t)/G(t) (F, G primitive integer polynomials,
c = c1/c2 in lowest terms) and t = m/n in lowest terms, N(t) is a rational cube iff the integer

    V(m, n) = c1 * c2^2 * F_h(m, n) * G_h(m, n)^2 * n^e,   e = (deg G - deg F) mod 3,

is a cube, where F_h, G_h are the homogenizations (G_h(m, n) != 0 is where the family is defined).
If for a prime l = 1 (mod 3) the reduction of V is a nonzero non-cube at every point of P^1(F_l),
then N(t) is never a rational cube: the whole family is excluded, at every height.  This script
recomputes the positive pairs of witness_search_parametric_curves.py (same curves and seeds),
tests l in PRIMES, and writes for each positive pair the first obstructing prime (or none).
With --export it also writes F, G, c and the cells of selected pairs for the Lean file.

Run:  /tmp/wss-venv/bin/python -B witness_search_parametric_local.py --degree 2 --random 150 --seed 21
"""

import argparse
import itertools
import json

import witness_search_parametric as wp
import witness_search_parametric_curves as wc

pari = wp.pari
PRIMES = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97]


def integer_form(N):
    """N = c * F/G with F, G primitive integer polynomials in t; returns (c1, c2, F, G)."""
    num, den = pari.numerator(N), pari.denominator(N)
    cn, cd = pari.content(num), pari.content(den)
    F, G = num / cn, den / cd
    c = cn / cd
    return int(pari.numerator(c)), int(pari.denominator(c)), F, G


def coeffs(poly):
    d = int(pari.poldegree(poly, "t"))
    return [int(pari.polcoef(poly, i, "t")) for i in range(d + 1)]


def hom_eval(cs, m, n, l):
    d = len(cs) - 1
    return sum(c * pow(m, i, l) * pow(n, d - i, l) for i, c in enumerate(cs)) % l


def obstruction(c1, c2, F, G, primes=PRIMES):
    fc, gc = coeffs(F), coeffs(G)
    e = (len(gc) - len(fc)) % 3
    K = c1 * c2 * c2
    for l in primes:
        if K % l == 0:
            continue
        cubes = {pow(x, 3, l) for x in range(l)}
        ok = True
        for m, n in [(1, 0)] + [(x, 1) for x in range(l)]:
            v = K * hom_eval(fc, m, n, l) * pow(hom_eval(gc, m, n, l), 2, l) * pow(n, e, l) % l
            if v == 0 or v in cubes:
                ok = False
                break
        if ok:
            return l
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--degree", type=int, default=2)
    ap.add_argument("--random", type=int, default=150)
    ap.add_argument("--seed", type=int, default=21)
    ap.add_argument("--coeff", type=int, default=2)
    ap.add_argument("--shard", default="0/1")
    ap.add_argument("--export", type=int, default=0,
                    help="export this many obstructed and unobstructed lowest-genus pairs")
    args = ap.parse_args()
    k, m = map(int, args.shard.split("/"))
    curves = wc.random_curves(args.degree, args.random, args.seed)[k::m]
    exported = {"obstructed": [], "open": []}
    for curve in curves:
        a, b, c, d = wp.euler(curve["p"], curve["q"])
        D, Hc = c**3 - a**3, d**3 - a**3
        M0, M1 = wp.to_w(D, a, c), wp.to_w(D, d, b)
        N0, N1 = wp.to_w(Hc, a, d), wp.to_w(Hc, c, b)
        combos = [v for v in itertools.product(range(-args.coeff, args.coeff + 1), repeat=2)
                  if v not in ((0, 0), (1, 0), (0, 1))]
        rows, cols = {}, {}
        for n0, n1 in combos:
            P = wp.add(wp.mul(M0, n0), wp.mul(M1, n1))
            if P is not None and P[0] != 0:
                rows[(n0, n1)] = wp.from_w(D, P)
            Q = wp.add(wp.mul(N0, n0), wp.mul(N1, n1))
            if Q is not None and Q[0] != 0:
                cols[(n0, n1)] = wp.from_w(Hc, Q)
        rect_pos, _ = wc.positive_intervals([a, c, d, b])
        out = {"curve": [curve["P"], curve["Q"], curve["k"]], "positive": 0, "obstructed": 0,
               "by_prime": {}, "open_pairs": []}
        if rect_pos:
            for (kr, (u, u2)), (kc, (s, s2)) in itertools.product(rows.items(), cols.items()):
                N = u**3 + s**3 - a**3
                if N == 0:
                    continue
                cells = [a, c, s, d, b, s2, u, u2]
                cubes = [f**3 for f in cells] + [N]
                if any(cubes[i] == cubes[j] for i in range(9) for j in range(i)):
                    continue
                goods, crit = wc.positive_intervals(cells)
                positive = False
                for r in goods:
                    for v in [r] + wc.interval_samples(r, crit):
                        try:
                            if pari.subst(N, "t", v) > 0 and all(pari.subst(f, "t", v) > 0 for f in cells):
                                positive = True
                                break
                        except Exception:
                            continue
                    if positive:
                        break
                if not positive:
                    continue
                out["positive"] += 1
                c1, c2, F, G = integer_form(N)
                l = obstruction(c1, c2, F, G)
                B = wp.branch_points(N)[0]
                if l:
                    out["obstructed"] += 1
                    out["by_prime"][l] = out["by_prime"].get(l, 0) + 1
                else:
                    out["open_pairs"].append({"row": kr, "col": kc, "B": B,
                                              "deg": [int(pari.poldegree(F, "t")),
                                                      int(pari.poldegree(G, "t"))]})
                if args.export:
                    key = "obstructed" if l else "open"
                    exported[key].append({"curve": out["curve"], "row": kr, "col": kc, "B": B, "l": l,
                                          "c": [c1, c2], "F": coeffs(F), "G": coeffs(G),
                                          "cells": [str(f) for f in cells]})
                    exported[key].sort(key=lambda r: (len(r["F"]) + len(r["G"]), r["B"]))
                    del exported[key][args.export:]
        out["by_prime"] = sorted(out["by_prime"].items())
        out["open_pairs"].sort(key=lambda r: r["B"])
        out["open_pairs"] = out["open_pairs"][:5]
        print(json.dumps(out), flush=True)
    if args.export:
        with open(f"witness_search_parametric_local.export.d{args.degree}.json", "w") as handle:
            json.dump(exported, handle)


if __name__ == "__main__":
    main()
