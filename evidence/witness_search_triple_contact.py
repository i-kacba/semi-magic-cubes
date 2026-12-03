#!/usr/bin/env python3
"""Designed families: conic bundles of the rectangle surface a^3 + b^3 = c^3 + d^3.

The rectangle [[a, c], [d, b]] lives on the Fermat cubic surface S1: a^3 + b^3 = c^3 + d^3, which
contains three rational lines.  Planes through a line cut S1 in that line and a conic, so each
line gives a conic bundle over the mu-line:

  A (line a = c, b = d):   a - c = mu (d - b),   d^2 + d b + b^2 = mu (a^2 + a c + c^2)
  C (line a = -b, c = -d): a + b = mu (c + d),   c^2 - c d + d^2 = mu (a^2 - a b + b^2)

(the bundle through a = d, b = c is the transpose of A).  For a rational mu whose conic has a
rational point (qfsolve), the conic is parametrized by lines through that point, which gives
rectangles with entries of degree 2 in t: the lowest-degree rational families of rectangles
other than the lines of S1, which are degenerate.  Sections, the ninth value N(t), the branch
count B (genus B - 2 of y^3 = N(t)), the degeneracy filter, positivity and the exact witness
search at all t of height <= --height are those of witness_search_parametric_curves.py.

Triple contact: within one bundle the only free parameter is mu, and a triple root of N in t
costs two conditions, so it cannot be imposed generically; the script records, per bundle, the
smallest B reached and every mu where B drops below the generic value of that section pair.

Run:  /tmp/wss-venv/bin/python -B witness_search_triple_contact.py --mu-height 12 --coeff 2
"""

import argparse
import itertools
import json
import math
import sys
import time

import cypari2

import witness_search_parametric as wp
import witness_search_parametric_curves as wc

pari = wp.pari
T = wp.T


def conic_family(bundle, mu):
    """Rectangle (a, b, c, d) as polynomials in t on the conic of `bundle` at `mu`, or None."""
    B_, C_, D_ = pari("B"), pari("C"), pari("D")
    if bundle == "A":
        A_ = C_ + mu * (D_ - B_)
        form = D_**2 + D_ * B_ + B_**2 - mu * (A_**2 + A_ * C_ + C_**2)
    else:
        # a + b = mu (c + d): parametrize with b = mu (c + d) - a; coordinates (a : c : d).
        A_ = pari("B")  # reuse symbol B as the coordinate a in this bundle
        bb = mu * (C_ + D_) - A_
        form = C_**2 - C_ * D_ + D_**2 - mu * (A_**2 - A_ * bb + bb**2)
    vars_ = [pari("B"), pari("C"), pari("D")]
    M = pari.matrix(3, 3)
    for i in range(3):
        for j in range(3):
            M[i, j] = pari.simplify(pari.deriv(pari.deriv(form, vars_[i]), vars_[j]) / 2)
    if pari.matdet(M) == 0:
        return None
    sol = pari.qfsolve(M * pari.denominator(M))
    if sol.type() != "t_COL":
        return None
    P0 = [sol[0], sol[1], sol[2]]
    # direction vectors spanning a complement of P0: lines P0 + t*e1 + e2 meet the conic again
    e = [[0, 0, 0], [0, 0, 0]]
    k = next(i for i in range(3) if P0[i] != 0)
    others = [i for i in range(3) if i != k]
    e[0][others[0]] = 1
    e[1][others[1]] = 1
    X = [P0[i] * 0 + e[0][i] * T + e[1][i] for i in range(3)]
    # second intersection of the line through P0 and X: point = Q(X) P0 - 2 B(P0, X) X
    def bil(u, v):
        return sum(u[i] * M[i, j] * v[j] for i in range(3) for j in range(3))
    q = bil(X, X)
    bpx = bil(P0, X)
    pt = [q * P0[i] - 2 * bpx * X[i] for i in range(3)]
    sub = {str(vars_[i]): pt[i] for i in range(3)}
    if bundle == "A":
        b_, c_, d_ = pt
        a_ = c_ + mu * (d_ - b_)
    else:
        a_, c_, d_ = pt
        b_ = mu * (c_ + d_) - a_
    a_, b_, c_, d_ = (pari.simplify(v) for v in (a_, b_, c_, d_))
    if any(pari.poldegree(v, "t") < 1 for v in (a_, b_, c_, d_)):
        return None
    assert pari.simplify(a_**3 + b_**3 - c_**3 - d_**3) == 0
    return a_, b_, c_, d_


def mus(height):
    out = set()
    for n in range(1, height + 1):
        for m in range(-height, height + 1):
            if m and math.gcd(m, n) == 1:
                out.add((m, n))
    return sorted(out, key=lambda r: (abs(r[0]) + r[1], r))


def run(bundle, mu, coeff, H):
    fam = conic_family(bundle, pari(mu[0]) / mu[1])
    if fam is None:
        return None
    a, b, c, d = fam
    rect_pos, _ = wc.positive_intervals([a, c, d, b])
    D, Hc = c**3 - a**3, d**3 - a**3
    if D == 0 or Hc == 0:
        return None
    M0, M1 = wp.to_w(D, a, c), wp.to_w(D, d, b)
    N0, N1 = wp.to_w(Hc, a, d), wp.to_w(Hc, c, b)
    combos = [v for v in itertools.product(range(-coeff, coeff + 1), repeat=2)
              if v not in ((0, 0), (1, 0), (0, 1))]
    rows, cols = {}, {}
    for n0, n1 in combos:
        try:
            P = wp.add(wp.mul(M0, n0), wp.mul(M1, n1))
            if P is not None and P[0] != 0:
                rows[(n0, n1)] = wp.from_w(D, P)
            Q = wp.add(wp.mul(N0, n0), wp.mul(N1, n1))
            if Q is not None and Q[0] != 0:
                cols[(n0, n1)] = wp.from_w(Hc, Q)
        except cypari2.PariError:
            continue
    rec = {"bundle": bundle, "mu": list(mu), "rect": [str(v) for v in (a, b, c, d)],
           "rect_positive": bool(rect_pos), "pairs": 0, "degenerate": 0, "positive": 0,
           "branch": {}, "low": [], "t_tested": 0, "cube_hits": 0, "hits": []}
    ts = wc.heights(H)
    for (kr, (u, u2)), (kc, (s, s2)) in itertools.product(rows.items(), cols.items()):
        N = u**3 + s**3 - a**3
        if N == 0:
            continue
        cells = [a, c, s, d, b, s2, u, u2]
        cubes = [f**3 for f in cells] + [N]
        if any(cubes[i] == cubes[j] for i in range(9) for j in range(i)):
            rec["degenerate"] += 1
            continue
        rec["pairs"] += 1
        Bn, dn, dd = wp.branch_points(N)
        rec["branch"][Bn] = rec["branch"].get(Bn, 0) + 1
        if Bn == 0:
            print(json.dumps({"ALERT": "nondegenerate family with N = const * cube",
                              "bundle": bundle, "mu": mu, "row": kr, "col": kc}), flush=True)
        positive = False
        if rect_pos:
            goods, crit = wc.positive_intervals(cells)
            for r in goods:
                for v in [r] + wc.interval_samples(r, crit):
                    try:
                        if pari.subst(N, "t", v) > 0 and all(pari.subst(f, "t", v) > 0 for f in cells):
                            positive = True
                            break
                    except cypari2.PariError:
                        continue
                if positive:
                    break
        if Bn <= 12 or positive:
            rec["low"].append({"B": Bn, "row": kr, "col": kc, "positive": positive, "degN": [dn, dd]})
        if not positive:
            continue
        rec["positive"] += 1
        for v in ts:
            try:
                Nv = pari.subst(N, "t", v)
            except cypari2.PariError:
                continue
            rec["t_tested"] += 1
            if not wc.is_rational_cube(Nv):
                continue
            rec["cube_hits"] += 1
            try:
                vals = [pari.subst(f, "t", v) for f in cells]
            except cypari2.PariError:
                rec["hits"].append({"row": kr, "col": kc, "t": str(v), "cells": None})
                continue
            distinct = len({str(x**3) for x in vals} | {str(Nv)}) == 9
            positive_all = all(x > 0 for x in vals) and Nv > 0
            rec["hits"].append({"row": kr, "col": kc, "t": str(v), "cells": [str(x) for x in vals] + [str(Nv)],
                                "distinct": distinct, "positive": positive_all})
            if distinct and positive_all:
                print(json.dumps({"ALERT": "nine-cube witness", "bundle": bundle, "mu": mu,
                                  "row": kr, "col": kc, "t": str(v)}), file=sys.stderr, flush=True)
    rec["branch"] = sorted(rec["branch"].items())
    rec["low"].sort(key=lambda r: r["B"])
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mu-height", type=int, default=6)
    ap.add_argument("--coeff", type=int, default=2)
    ap.add_argument("--height", type=int, default=12)
    ap.add_argument("--bundles", default="AC")
    ap.add_argument("--shard", default="0/1")
    args = ap.parse_args()
    k, m = map(int, args.shard.split("/"))
    jobs = [(bd, mu) for bd in args.bundles for mu in mus(args.mu_height)][k::m]
    for bundle, mu in jobs:
        t0 = time.time()
        rec = run(bundle, mu, args.coeff, args.height)
        if rec is None:
            print(json.dumps({"bundle": bundle, "mu": list(mu), "skip": "no rational point or degenerate"}),
                  flush=True)
            continue
        rec["seconds"] = round(time.time() - t0, 1)
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
