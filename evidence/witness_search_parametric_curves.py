#!/usr/bin/env python3
"""Conic and cubic families of Euler rectangles: ninth-cell covers and an exact witness search.

Curves in Euler's (p, q) plane: p = P(t)/k, q = Q(t)/k with integer polynomials of degree <= d
(d = 2 conics, d = 3 cubics), coefficients in [-2, 2], k in {1, 2, 3}, max degree exactly d, and
t -> (p, q) birational onto its image (gcd(P(s)-P(t0), Q(s)-Q(t0)) = s - t0 at two values t0), so
no family is a reparametrized line.  The rectangle [[a, c], [d, b]], the sections
n0 M0 + n1 M1, m0 M0' + m1 M1' (coefficients in [-coeff, coeff]) and the cover y^3 = N(t),
N = u^3 + s^3 - a^3, are those of witness_search_parametric.py; pairs that repeat a cube
identically are discarded.

Positivity: the eight cells change sign only at real zeros or poles, so the script isolates
those (polrootsreal) and tests one rational point in every interval between them; on each
interval where all eight cells are positive it samples N at 17 points.  A pair is "positive"
when some sampled t makes all nine values positive.

Witness search: for every positive pair, every t = m/n with |m| <= H, 1 <= n <= H,
gcd(m, n) = 1 is tested exactly: N(t) a rational cube (sqrtnint on numerator and denominator),
then all nine roots positive and pairwise distinct.  A hit prints ALERT and the exact grid.

Run:  /tmp/wss-venv/bin/python -B witness_search_parametric_curves.py --degree 2 --random 60 --shard 0/3
"""

import argparse
import itertools
import json
import math
import random
import sys
import time

import cypari2

import witness_search_parametric as wp

pari = wp.pari
T = wp.T


def birational(P, Q):
    for t0 in (pari("7/3"), pari("-5/2")):
        Ps = pari.subst(P, "t", pari("s"))
        Qs = pari.subst(Q, "t", pari("s"))
        g = pari.gcd(Ps - pari.subst(P, "t", t0), Qs - pari.subst(Q, "t", t0))
        if int(pari.poldegree(g, "s")) != 1:
            return False
    return True


def random_curves(degree, count, seed):
    rng = random.Random(seed)
    out = []
    seen = set()
    while len(out) < count:
        cp = tuple(rng.randint(-2, 2) for _ in range(degree + 1))
        cq = tuple(rng.randint(-2, 2) for _ in range(degree + 1))
        k = rng.choice([1, 2, 3])
        if (cp[-1], cq[-1]) == (0, 0) or (cp, cq, k) in seen:
            continue
        seen.add((cp, cq, k))
        P = sum(c * T**i for i, c in enumerate(cp))
        Q = sum(c * T**i for i, c in enumerate(cq))
        if pari.poldegree(P, "t") < 1 and pari.poldegree(Q, "t") < 1:
            continue
        if not birational(P, Q):
            continue
        out.append({"P": list(cp), "Q": list(cq), "k": k, "p": P / k, "q": Q / k})
    return out


def real_roots(poly):
    """Real roots of a squarefree polynomial in t (floats).

    polrootsreal occasionally fails on large-coefficient polynomials ("forbidden comparison
    t_COMPLEX"); then isolate factor by factor, and as a last resort take the complex roots
    at high precision and keep those whose imaginary part vanishes to that precision.
    """
    try:
        return [float(r) for r in pari.polrootsreal(poly)]
    except cypari2.PariError:
        pass
    out = []
    for factor in pari.factor(poly)[0]:
        try:
            out.extend(float(r) for r in pari.polrootsreal(factor))
        except cypari2.PariError:
            for r in pari.polroots(factor, precision=512):
                if abs(float(pari.imag(r))) <= 1e-40 * max(1.0, abs(float(pari.real(r)))):
                    out.append(float(pari.real(r)))
    return out


def real_critical(f):
    """Real zeros and poles of a rational function in t (floats)."""
    pts = []
    for part in (pari.numerator(f), pari.denominator(f)):
        part = pari.Pol(part, "t")
        if pari.poldegree(part, "t") <= 0:
            continue
        sq = part / pari.gcd(part, pari.deriv(part, "t"))
        pts.extend(real_roots(sq))
    return pts


def test_points(crit):
    """One rational point inside every open interval cut out by the critical values."""
    xs = sorted(set(round(x, 12) for x in crit))
    if not xs:
        return [pari(0)]
    pts = [xs[0] - 1.0] + [(x + y) / 2 for x, y in zip(xs, xs[1:])] + [xs[-1] + 1.0]
    out = []
    for i, v in enumerate(pts):
        lo = xs[i - 1] if i > 0 else v - 1.0
        hi = xs[i] if i < len(xs) else v + 1.0
        r = pari.bestappr(pari(repr(v)), 10**6)
        if not (lo < float(r) < hi):
            r = pari(f"{round(v * 10**9)}/{10**9}")
        out.append(r)
    return out


def positive_intervals(funcs):
    """Rational test points t (one per sign interval) where all funcs are positive."""
    crit = []
    for f in funcs:
        crit.extend(real_critical(f))
    good = []
    for r in test_points(crit):
        try:
            if all(pari.subst(f, "t", r) > 0 for f in funcs):
                good.append(r)
        except cypari2.PariError:
            continue
    return good, sorted(set(round(x, 12) for x in crit))


def interval_samples(r, crit, count=17):
    """Rational samples inside the critical interval containing r."""
    x = float(r)
    lo = max([c for c in crit if c < x], default=x - 50.0)
    hi = min([c for c in crit if c > x], default=x + 50.0)
    return [pari.bestappr(pari(repr(lo + (hi - lo) * (i + 1) / (count + 1))), 10**8)
            for i in range(count)]


def is_rational_cube(v):
    if v == 0:
        return True
    num, den = abs(int(pari.numerator(v))), int(pari.denominator(v))
    return int(pari.sqrtnint(num, 3)) ** 3 == num and int(pari.sqrtnint(den, 3)) ** 3 == den


def heights(H):
    return [pari(m) / n for n in range(1, H + 1) for m in range(-H, H + 1) if math.gcd(m, n) == 1]


def run_curve(curve, coeff, H, best_keep):
    a, b, c, d = wp.euler(curve["p"], curve["q"])
    x1 = a
    D, Hc = c**3 - a**3, d**3 - a**3
    M0, M1 = wp.to_w(D, a, c), wp.to_w(D, d, b)
    N0, N1 = wp.to_w(Hc, a, d), wp.to_w(Hc, c, b)
    combos = [v for v in itertools.product(range(-coeff, coeff + 1), repeat=2)
              if v not in ((0, 0), (1, 0), (0, 1))]
    rows, cols = {}, {}
    for n0, n1 in combos:
        P = wp.add(wp.mul(M0, n0), wp.mul(M1, n1))
        if P is not None and P[0] != 0:
            rows[(n0, n1)] = wp.from_w(D, P)
        Q = wp.add(wp.mul(N0, n0), wp.mul(N1, n1))
        if Q is not None and Q[0] != 0:
            cols[(n0, n1)] = wp.from_w(Hc, Q)
    rect_pos, _ = positive_intervals([a, c, d, b])
    stats = {"pairs": 0, "degenerate": 0, "positive": 0, "t_tested": 0, "cube_hits": 0,
             "rect_positive": bool(rect_pos), "branch_hist": {}}
    hits, best = [], []
    ts = heights(H)
    for (kr, (u, u2)), (kc, (s, s2)) in itertools.product(rows.items(), cols.items()):
        N = u**3 + s**3 - x1**3
        if N == 0:
            continue
        cells = [a, c, s, d, b, s2, u, u2]
        cubes = [f**3 for f in cells] + [N]
        if any(cubes[i] == cubes[j] for i in range(9) for j in range(i)):
            stats["degenerate"] += 1
            continue
        stats["pairs"] += 1
        B, dn, dd = wp.branch_points(N)
        stats["branch_hist"][B] = stats["branch_hist"].get(B, 0) + 1
        if B == 0:
            print(json.dumps({"ALERT": "nondegenerate curve with N = const * cube", "curve":
                              [curve["P"], curve["Q"], curve["k"]], "row": kr, "col": kc}), flush=True)
        positive = False
        if rect_pos:
            goods, crit = positive_intervals(cells)
            for r in goods:
                for v in [r] + interval_samples(r, crit):
                    try:
                        if pari.subst(N, "t", v) > 0 and all(pari.subst(f, "t", v) > 0 for f in cells):
                            positive = True
                            break
                    except cypari2.PariError:
                        continue
                if positive:
                    break
        if not positive:
            continue
        stats["positive"] += 1
        best.append((B, kr, kc, dn, dd, N, cells))
        best.sort(key=lambda r: r[0])
        del best[best_keep:]
        for v in ts:
            try:
                Nv = pari.subst(N, "t", v)
            except cypari2.PariError:
                continue
            stats["t_tested"] += 1
            if not is_rational_cube(Nv):
                continue
            stats["cube_hits"] += 1
            try:
                vals = [pari.subst(f, "t", v) for f in cells]
            except cypari2.PariError:
                # A cell has a pole at this t: no grid there (degenerate specialization).
                hits.append({"curve": [curve["P"], curve["Q"], curve["k"]], "row": kr, "col": kc,
                             "t": str(v), "cells": None, "distinct": False, "positive": False})
                continue
            Z = pari.sqrtn(Nv, 3) if Nv >= 0 else -pari.sqrtn(-Nv, 3)
            grid = [str(x) for x in vals] + [str(Nv)]
            distinct = len(set(str(x**3) for x in vals) | {str(Nv)}) == 9
            positive_all = all(x > 0 for x in vals) and Nv > 0
            rec = {"curve": [curve["P"], curve["Q"], curve["k"]], "row": kr, "col": kc,
                   "t": str(v), "cells": grid, "distinct": distinct, "positive": positive_all}
            hits.append(rec)
            if distinct and positive_all:
                print(json.dumps({"ALERT": "nine-cube witness", **rec}), file=sys.stderr, flush=True)
    return stats, hits, best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--degree", type=int, default=2)
    ap.add_argument("--random", type=int, default=20)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--coeff", type=int, default=2)
    ap.add_argument("--height", type=int, default=12)
    ap.add_argument("--shard", default="0/1")
    ap.add_argument("--best", type=int, default=3, help="lowest-genus positive pairs kept per curve")
    ap.add_argument("--exclude-jsonl", nargs="*", default=[],
                    help="skip curves already recorded in these output files (resume)")
    args = ap.parse_args()
    k, m = map(int, args.shard.split("/"))
    done = set()
    for path in args.exclude_jsonl:
        with open(path) as handle:
            for line in handle:
                try:
                    done.add(json.dumps(json.loads(line)["curve"]))
                except (json.JSONDecodeError, KeyError):
                    continue
    curves = [c for c in random_curves(args.degree, args.random, args.seed)
              if json.dumps([c["P"], c["Q"], c["k"]]) not in done][k::m]
    for curve in curves:
        t0 = time.time()
        stats, hits, best = run_curve(curve, args.coeff, args.height, args.best)
        rec = {"degree": args.degree, "curve": [curve["P"], curve["Q"], curve["k"]],
               "seconds": round(time.time() - t0, 1), **stats,
               "branch_hist": sorted(stats["branch_hist"].items()),
               "best_positive": [{"B": r[0], "genus": r[0] - 2, "row": r[1], "col": r[2],
                                  "degN": [r[3], r[4]]} for r in best],
               "hits": hits}
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
