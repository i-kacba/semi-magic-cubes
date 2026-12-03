#!/usr/bin/env python3
"""The ellipse family modulo transposition, as a cyclic cover of the plane (a : b : e).

The transposition c <-> d of Euler's rectangle (WitnessTripleContact.lean: tau_rect) acts on the
rectangle surface S1: a^3 + b^3 = c^3 + d^3 with invariants a, b, e = c + d, f = c d, and
f = (e^3 - a^3 - b^3)/(3e) on S1.  So S1/transposition is the plane P^2_(a:b:e), and (a : b : e)
lifts to a rational rectangle iff c, d (roots of X^2 - e X + f) are rational:

    3 e (4 a^3 + 4 b^3 - e^3) is a rational square.                                   (lift)

With new row M0 - M1 and new column M0' - M1' the chord slope is lambda = e/(a + b) for both, and
u = kappa c - A0, s = kappa d - A0 with kappa, A0 functions of (a, b, e) only, so the ninth value
N = u^3 + s^3 - a^3 is a function of (a : b : e).  The script computes N = M / ((a + b)^3 - e^3)^3,
M a ternary form, its singular points, their multiplicities and tangent cones, and M on the
special lines.  The ellipses p^2 + 3q^2 = mu (bundle C: a + b = mu e) are the lines through the
9-fold point (1 : -1 : 0), where M leaves a cubic: the quotient cubics Gamma_mu.

Run:  /tmp/wss-venv/bin/python -B witness_search_quotient_plane.py
"""

import json

import cypari2

pari = cypari2.Pari()
pari.allocatemem(1 << 33)
a, b, e = pari("a"), pari("b"), pari("e")


def tdeg(f):
    return int(pari.poldegree(pari.substvec(f, ["a", "b", "e"], [pari("x*a"), pari("x*b"), pari("x*e")]), "x"))


def multiplicity(M, pt):
    T = pari("T")
    loc = pari.substvec(M, ["a", "b", "e"], [pt[0] + T * pari("X"), pt[1] + T * pari("Y"), pt[2] + T * pari("Z")])
    k = 0
    while pari.polcoef(loc, k, "T") == 0:
        k += 1
    return k, str(pari.factor(pari.polcoef(loc, k, "T")))


def branch_form():
    """(M, den) with N = M / den, den = ((a + b)^3 - e^3)^3."""
    lam = e / (a + b)
    kap = (2 * lam ** 3 + 1) / (lam ** 3 - 1)
    A0 = lam * ((lam ** 3 + 2) * a + (lam ** 3 - 1) * b) / (lam ** 3 - 1)
    f = (e ** 3 - a ** 3 - b ** 3) / (3 * e)
    S, P = kap * e - 2 * A0, kap ** 2 * f - kap * A0 * e + A0 ** 2      # u + s, u s
    N = pari.simplify(S ** 3 - 3 * P * S - a ** 3)
    return pari.numerator(N), pari.denominator(N)


def main():
    M, den = branch_form()
    rep = {"deg_M": tdeg(M), "M_irreducible": int(pari.matsize(pari.factor(M))[0]) == 1,
           "denominator": str(pari.factor(den)),
           "denominator_is_((a+b)^3-e^3)^3": bool(pari.simplify(den - ((a + b) ** 3 - e ** 3) ** 3) == 0)}
    # cross-check against the closed chord formula at a random rectangle on S1
    # singular points: chart e = 1 by resultants, plus the line e = 0
    f1, fa, fb = (pari.subst(g, "e", 1) for g in (M, pari.deriv(M, "a"), pari.deriv(M, "b")))
    g = pari.gcd(pari.polresultant(fa, fb, "b"), pari.polresultant(f1, fa, "b"))
    rep["singular_a_values_chart_e1"] = [str(h) for h in pari.factor(g)[0]]
    pts = {"(1:-1:0)": (1, -1, 0), "(0:0:1)": (0, 0, 1), "(1:1:2)": (1, 1, 2)}
    rep["multiplicities"] = {k: multiplicity(M, v) for k, v in pts.items()}
    lines = {"a+b=e (mu=1)": {"e": a + b}, "a=b": {"b": a}, "a=-b (mu=0)": {"b": -a}, "e=0": {"e": 0},
             "a=0": {"a": 0}, "b=0": {"b": 0}}
    rep["restrictions"] = {}
    for name, sub in lines.items():
        h = pari.substvec(M, list(sub.keys()), list(sub.values()))
        fac = pari.factor(h)
        rep["restrictions"][name] = [[str(x), int(k)] for x, k in zip(fac[0], fac[1])]
    # one ellipse: a + b = (3/4) e gives 9 + 3
    h = pari.substvec(M, ["b"], [pari("3/4") * e - a])
    fac = pari.factor(h)
    rep["restrictions"]["a+b=3/4 e (mu=3/4)"] = [[str(x)[:80], int(k)] for x, k in zip(fac[0], fac[1])]
    print(json.dumps(rep, indent=1))


if __name__ == "__main__":
    main()
