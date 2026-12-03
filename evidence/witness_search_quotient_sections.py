#!/usr/bin/env python3
"""Sections of the quotient fibration and lines of the quotient plane.

Modulo transposition the ellipse family is the cyclic cover Z^3 = M(a, b, e), s^2 = 3e(4a^3 + 4b^3 - e^3)
of the plane (a : b : e) (witness_search_quotient_plane.py).  The fiber over mu (the line a + b = mu e,
affine coordinate w = a/e) is the plane cubic Gamma_mu: Z^3 = G(mu; w) = M(w, mu - w, 1) with lift
condition delta(mu, w) = 3(4 mu (3w^2 - 3 mu w + mu^2) - 1) a square.

1. Sections.  M is minus a cube on the line a = b, so O(mu) = (mu/2, -mu(mu^3 - 1)/2) is a section of
   Gamma -> P^1_mu.  With O as origin the script forms the sections +-n (O*O) over Q(mu) and, for each,
   the hyperelliptic curve s^2 = delta(mu, w(mu)) on which a section lifts to genuine rectangles;
   its genus decides whether a section can carry infinitely many points of the ellipse family.
2. Lines.  Every line alpha a + beta b + gamma e = 0 with |alpha|, |beta|, |gamma| <= --height: the
   branch counts B3 of the cube cover and B2 of the lift cover (genus <= 1 needs B3 + B2 small).

Run:  /tmp/wss-venv/bin/python -B witness_search_quotient_sections.py --multiples 5 --height 8
"""

import argparse
import itertools
import json
import math

import witness_search_quotient_plane as qp

pari = qp.pari


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--multiples", type=int, default=5)
    ap.add_argument("--height", type=int, default=8)
    args = ap.parse_args()
    M, _ = qp.branch_form()
    mu, w = pari("mu"), pari("w")
    G = pari.simplify(pari.substvec(M, ["a", "b", "e"], [w, mu - w, 1]))
    g = [pari.polcoef(G, i, "w") for i in range(4)]
    delta = 3 * (4 * mu * (3 * w ** 2 - 3 * mu * w + mu ** 2) - 1)

    def third(P, Q):
        (w1, z1), (w2, z2) = P, Q
        if pari.simplify(w1 - w2) == 0:
            lam = pari.subst(pari.deriv(G, "w"), "w", w1) / (3 * z1 ** 2)
        else:
            lam = (z2 - z1) / (w2 - w1)
        lam = pari.simplify(lam)
        w3 = pari.simplify(-(3 * lam ** 2 * (z1 - lam * w1) - g[2]) / (lam ** 3 - g[3]) - w1 - w2)
        return w3, pari.simplify(z1 + lam * (w3 - w1))

    O = (mu / 2, -mu * (mu ** 3 - 1) / 2)
    assert pari.simplify(O[1] ** 3 - pari.subst(G, "w", O[0])) == 0
    OO = third(O, O)

    def add(P, Q):
        return third(O, third(P, Q))

    def lift_genus(P):
        d = pari.simplify(pari.subst(delta, "w", P[0]))
        f = pari.factor(pari.numerator(d) * pari.denominator(d))
        deg = sum(int(pari.poldegree(h, "mu")) for h, k in zip(f[0], f[1]) if int(k) % 2 and pari.poldegree(h, "mu") > 0)
        return deg, (deg + 1) // 2 - 1

    out = {"G_leading": str(g[3]), "sections": []}
    cur = None
    for n in range(1, args.multiples + 1):
        cur = OO if cur is None else add(cur, OO)
        for sign, P in (("+", cur), ("-", third(OO, cur))):
            degw = max(int(pari.poldegree(pari.numerator(P[0]), "mu")), int(pari.poldegree(pari.denominator(P[0]), "mu")))
            deg, gen = lift_genus(P)
            out["sections"].append({"section": f"{sign}{n}(O*O)", "deg_w": degw, "lift_sqfree_degree": deg, "lift_genus": gen})
    # lines of the quotient plane
    DL = pari("3*e*(4*a^3+4*b^3-e^3)")
    s = pari("s")

    def orders(form, deg):
        if form == 0:
            return None
        d = int(pari.poldegree(form, "s"))
        res = [(1, deg - d)] if deg > d else []
        if d > 0:
            f = pari.factor(form)
            res += [(int(pari.poldegree(h, "s")), int(k)) for h, k in zip(f[0], f[1]) if pari.poldegree(h, "s") > 0]
        return res

    H = args.height
    seen, hist, low = set(), {}, []
    for al, be, ga in itertools.product(range(-H, H + 1), repeat=3):
        if (al, be, ga) == (0, 0, 0) or math.gcd(math.gcd(al, be), ga) != 1 or (-al, -be, -ga) in seen:
            continue
        seen.add((al, be, ga))
        K = pari.matkerint(pari.matrix(1, 3, [al, be, ga]))
        pt = [s * int(K[i, 0]) + int(K[i, 1]) for i in range(3)]
        om = orders(pari.substvec(M, ["a", "b", "e"], pt), 12)
        od = orders(pari.substvec(DL, ["a", "b", "e"], pt), 4)
        if om is None or od is None:      # line inside a branch locus (e = 0 for the lift)
            hist["inside a branch locus"] = hist.get("inside a branch locus", 0) + 1
            continue
        B3 = sum(dg for dg, k in om if k % 3)
        B2 = sum(dg for dg, k in od if k % 2)
        kind = "fiber (a + b = mu e)" if al == be else "other"
        hist[f"{kind} B3={B3} B2={B2}"] = hist.get(f"{kind} B3={B3} B2={B2}", 0) + 1
        if kind == "other" and B3 <= 6:
            low.append({"line": [al, be, ga], "B3": B3, "B2": B2, "M_orders": om, "lift_orders": od})
    out["lines"] = {"count": len(seen), "histogram_B3_le_6": {k: v for k, v in sorted(hist.items())
                                                             if "B3=" not in k or int(k.split("B3=")[1].split()[0]) <= 6},
                    "other_lines_B3_le_6": low}
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
