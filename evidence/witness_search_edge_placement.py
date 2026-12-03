#!/usr/bin/env python3
"""The other missing-cell placement on the ellipse fibers: genus of the chained family.

Up to the symmetries that fix the Euler rectangle R = {0,1} x {0,1}, an eight-cube grid built on R
misses either the corner (2, 2) (witness_search_triple_contact_sieve.py: new row and new column are
sections of curves defined by R alone) or an edge cell, here (0, 2).  In the edge placement

  * the new row (x20, x21) = (u, u2) is a section n0 M0 + n1 M1 of E_D: Y^3 - X^3 = D, D = c^3 - a^3,
    with M0 = (a, c), M1 = (d, b), exactly as before;
  * the column cells (x12, x22) form a point of E_D': Y^3 - X^3 = D', D' = u^3 - d^3, which depends
    on the new row and carries the points P1 = (d, u) (column 0) and P2 = (b, u2) (column 1);
    the column is the section k1 P1 + k2 P2;
  * the ninth value is x02^3 = x12^3 + a^3 - d^3.

On the ellipse p^2 + 3q^2 = mu (conic bundle C) the rectangle and the first sections are quadratic
in t; this script computes the ninth value of the chained family and the genus B - 2 of its cube
cover for every pair of small sections, to compare with genus 4 of the corner placement.  It also
flags sign-degenerate pairs (a cell identically equal to minus another cell, never all positive) and
pairs that are the corner family itself on another fiber (the rectangle R' = [[d, b], [u, u2]] lies
in bundle C with constant mu').

Run:  /tmp/wss-venv/bin/python -B witness_search_edge_placement.py --mu 3/4 4/3 --coeff 1
"""

import argparse
import itertools
import json
import time
from fractions import Fraction

import witness_search_parametric as wp
import witness_search_triple_contact as tc

pari = wp.pari


def combos(k):
    return [v for v in itertools.product(range(-k, k + 1), repeat=2) if v not in ((0, 0), (1, 0), (0, 1))]


def run(mu, coeff):
    fam = tc.conic_family("C", pari(mu.numerator) / mu.denominator)
    if fam is None:
        return []
    a, b, c, d = fam
    D = c ** 3 - a ** 3
    M0, M1 = wp.to_w(D, a, c), wp.to_w(D, d, b)
    out = []
    for n0, n1 in combos(coeff):
        P = wp.add(wp.mul(M0, n0), wp.mul(M1, n1))
        if P is None or P[0] == 0:
            continue
        u, u2 = wp.from_w(D, P)
        Dp = u ** 3 - d ** 3
        if Dp == 0:
            continue
        assert pari.simplify(u2 ** 3 - b ** 3 - Dp) == 0
        P1, P2 = wp.to_w(Dp, d, u), wp.to_w(Dp, b, u2)
        for k1, k2 in combos(coeff):
            t0 = time.time()
            Q = wp.add(wp.mul(P1, k1), wp.mul(P2, k2))
            if Q is None or Q[0] == 0:
                continue
            x12, x22 = wp.from_w(Dp, Q)
            N = x12 ** 3 + a ** 3 - d ** 3
            if N == 0:
                continue
            cells = [a, c, d, b, u, u2, x12, x22]
            cubes = [f ** 3 for f in cells] + [N]
            degenerate = any(pari.simplify(cubes[i] - cubes[j]) == 0 for i in range(9) for j in range(i))
            # a cell identically minus another cell can never be positive together with it
            sign_degenerate = any(pari.simplify(cells[i] + cells[j]) == 0 for i in range(8) for j in range(i))
            # the rectangle R' = [[d, b], [u, u2]] in bundle C (a' + b' = mu' (c' + d')) with constant mu'
            mu_prime = None
            if pari.simplify(b + u) != 0:
                ratio = pari.simplify((d + u2) / (b + u))
                if pari.poldegree(pari.numerator(ratio), "t") <= 0 and pari.poldegree(pari.denominator(ratio), "t") <= 0:
                    mu_prime = str(ratio)
            B, dn, dd = wp.branch_points(N)
            cell_deg = max(max(int(pari.poldegree(pari.numerator(f), "t")), int(pari.poldegree(pari.denominator(f), "t")))
                           for f in cells)
            out.append({"mu": str(mu), "row": [n0, n1], "col": [k1, k2], "degenerate": degenerate,
                        "sign_degenerate": sign_degenerate, "corner_family_on_mu": mu_prime, "branch_points": B, "genus": B - 2, "deg_num": dn, "deg_den": dd,
                        "max_cell_degree": cell_deg, "seconds": round(time.time() - t0, 2)})
            print(json.dumps(out[-1]), flush=True)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mu", nargs="+", default=["3/4"])
    ap.add_argument("--coeff", type=int, default=1)
    args = ap.parse_args()
    summary = []
    for m in args.mu:
        res = run(Fraction(m), args.coeff)
        nd = [r for r in res if not r["degenerate"]]
        summary.append({"mu": m, "pairs": len(res), "nondegenerate": len(nd),
                        "min_genus": min((r["genus"] for r in nd), default=None)})
    print(json.dumps({"summary": summary}), flush=True)


if __name__ == "__main__":
    main()
