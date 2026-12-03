#!/usr/bin/env python3
"""Hypothesis (R) of axial_marked_rank.md on every rectangle of the product sieve.

(R): no positive rectangle has dependent row points and dependent column points.  For each
primitive rectangle x1^3 + y1^3 = x2^3 + y2^3 with roots <= --max-root, compute the 2x2
Neron-Tate height matrix of its two marked points on E_D and on E_H.  A determinant that is
zero to working precision (relative to the product of the heights) flags a dependent pair;
flagged pairs are then confirmed exactly by finding small n, m, torsion T with nP = mQ + T.

Run:  /tmp/wss-venv/bin/python -B witness_search_rectangle_dependence.py --max-root 4000
"""

import argparse
import json

import witness_search_rectangle_product as w

pari = w.pari


def dependent(d, P, Q):
    E = pari.ellinit([0, 0, 0, 0, -432 * d * d])
    pts = [w.pari_point(*w.to_weierstrass(d, *P)), w.pari_point(*w.to_weierstrass(d, *Q))]
    M = pari.ellheightmatrix(E, pts)
    det = float(pari.matdet(M))
    rel = det / float(M[0, 0] * M[1, 1])
    if rel > 1e-25:
        return False, rel, None
    tors = pari.elltors(E)
    torsion = [pari([0])]
    if int(tors[0]) > 1:
        T = list(tors[2])[0]
        torsion += [pari.ellmul(E, T, k) for k in range(1, int(tors[0]))]
    for n in range(1, 13):
        nP = pari.ellmul(E, pts[0], n)
        for m in range(-12, 13):
            mQ = pari.ellmul(E, pts[1], m)
            for T in torsion:
                if pari.elladd(E, mQ, T) == nP:
                    return True, rel, (n, m)
    return True, rel, "unconfirmed"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-root", type=int, default=4000)
    args = ap.parse_args()
    one_side = []
    both = []
    count = 0
    for rect in w.rectangles(args.max_root):
        x1, y1, x2, y2 = rect
        D, H = x2**3 - x1**3, y2**3 - x1**3
        dD = dependent(D, (x1, x2), (y2, y1))
        dH = dependent(H, (x1, y2), (x2, y1))
        count += 1
        if dD[0] or dH[0]:
            rec = {"rect": rect, "D": D, "H": H, "dependent_D": dD[0], "relation_D": dD[2],
                   "dependent_H": dH[0], "relation_H": dH[2]}
            (both if dD[0] and dH[0] else one_side).append(rec)
    print(json.dumps({"rectangles": count, "one_side_dependent": len(one_side),
                      "both_sides_dependent": len(both), "one_side": one_side, "both": both}))


if __name__ == "__main__":
    main()
