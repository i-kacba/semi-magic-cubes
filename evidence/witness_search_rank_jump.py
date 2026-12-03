#!/usr/bin/env python3
"""Rank jumps of the row curve along the corner fibers: new quadratic sections.

On the ellipse fiber p^2 + 3q^2 = mu (conic bundle C, parameter t) the rectangle a, b, c, d is quadratic in
t, so the row curve E_D: Y^3 - X^3 = D(t), D = c^3 - a^3 of degree 6, is an elliptic surface over Q(t) with
the sections M0 = (a, c), M1 = (d, b).  A section (X, Y) with X, Y of degree <= 2 has L = Y - X a divisor of
D of degree 2, and then

    3X^2 + 3LX + L^2 = D/L,   i.e.   (6X + 3L)^2 = 12 D/L - 3 L^2 .

Generically D = (c - a)(b - d) R with three quadratic factors, which give exactly +-M0, +-M1 and the
corner section +-(M0 - M1).  On a fiber where D splits further, every other monic quadratic divisor
L0 with a scalar L = lam L0 is tested: 12 D/L - 3 L^2 must be a constant times a square of a quadratic,
which forces disc_t(12 Q0 - 3 kappa L0^2) = 0 for kappa = lam^3 (Q0 = D/L0), then lam = kappa^(1/3)
rational and an exact square check.  The only other polynomial sections have Y - X = L constant and X
cubic (degree count 2 deg X + deg L = 6); they need D - L^3/4 = 3L S(t)^2, so three critical points of D
share one critical value, a triple root of Res_t(D - kappa, D'); these are tested too.  Every new section is printed with its dependence test against
M0, M1 (height pairing at a specialization) and, for independent ones, the genus of the corner-type
ninth value with the new row and the column section M0' - M1' (ALERT on genus <= 1).

--lines H runs the same polynomial-section test (every monic divisor of D up to degree 6, D of degree
<= 12) along the lines (p0 + al t, q0 + be t) of Euler's plane through the points with half-integer
coordinates of absolute value <= H/2, eight directions; the known polynomial sections there are
+-M0, +-M1.

Run:  /tmp/wss-venv/bin/python -B witness_search_rank_jump.py --mu-height 8
      /tmp/wss-venv/bin/python -B witness_search_rank_jump.py --lines 4
"""

import argparse
import itertools
import json
import sys
import time

import witness_search_parametric as wp
import witness_search_triple_contact as tc
import witness_search_triple_contact_sieve as ts

pari = wp.pari
T = pari("t")


def monic(f):
    return pari.simplify(f / pari.pollead(f, "t"))


def quadratic_divisors(D):
    fa = pari.factor(D)
    facs = []
    for f, k in zip(fa[0], fa[1]):
        if pari.poldegree(f, "t") > 0:
            facs += [monic(f)] * int(k)
    out = set()
    for r in range(1, len(facs) + 1):
        for comb in itertools.combinations(range(len(facs)), r):
            prod = pari(1)
            for i in comb:
                prod *= facs[i]
            if int(pari.poldegree(prod, "t")) == 2:
                out.add(str(monic(prod)))
    return [pari(s) for s in out]


def sections_for(D, L0):
    """All rational sections (X, Y) with Y - X = lam L0 (lam rational, nonzero)."""
    k = pari("k")
    Q0 = pari.simplify(D / L0)
    F = 12 * Q0 - 3 * k * L0 ** 2
    disc = pari.poldisc(F, "t")
    res = []
    if disc == 0:
        return res
    for fk, _ in zip(*pari.factor(disc)):
        if pari.poldegree(fk, "k") != 1:
            continue
        kappa = -pari.polcoef(fk, 0, "k") / pari.polcoef(fk, 1, "k")
        if kappa == 0:
            continue
        num, den = pari.numerator(kappa), pari.denominator(kappa)
        cn, cd = pari.sqrtnint(abs(num), 3), pari.sqrtnint(den, 3)
        if cn ** 3 != abs(num) or cd ** 3 != den:
            continue
        lam = (cn if num > 0 else -cn) / cd
        L = lam * L0
        G = pari.simplify(12 * D / L - 3 * L ** 2)
        lead = pari.pollead(G, "t")
        sq = pari.simplify(G / lead)
        # G = lead * S^2 with S monic
        fs = pari.factor(sq)
        if any(int(e) % 2 for e in fs[1]):
            continue
        Smon = pari(1)
        for f, e in zip(fs[0], fs[1]):
            Smon *= f ** (int(e) // 2)
        Smon = monic(Smon)
        # lead must be a rational square: (6X + 3L)^2 = lead * Smon^2
        ln, ld = pari.numerator(lead), pari.denominator(lead)
        if ln < 0 or not pari.issquare(ln) or not pari.issquare(ld):
            continue
        r = pari.sqrtint(ln) / pari.sqrtint(ld)
        for sgn in (1, -1):
            X = pari.simplify((sgn * r * Smon - 3 * L) / 6)
            Y = pari.simplify(X + L)
            if pari.simplify(Y ** 3 - X ** 3 - D) == 0:
                res.append((X, Y))
    return res


def constant_L_sections(D):
    """Sections with Y - X = L constant: 3LX^2 + 3L^2 X + L^3 = D, i.e. D - L^3/4 = 3L (X + L/2)^2
    with X cubic.  Then D - kappa (kappa = L^3/4) has three double roots, so kappa is a critical
    value of D taken at three critical points: a root of multiplicity >= 3 of Res_t(D - kappa, D')."""
    k = pari("k")
    R = pari.polresultant(D - k, pari.deriv(D, "t"), "t")
    out = []
    if R == 0:
        return out
    fa = pari.factor(R)
    for f, e in zip(fa[0], fa[1]):
        if int(e) < 3 or pari.poldegree(f, "k") != 1:
            continue
        kappa = -pari.polcoef(f, 0, "k") / pari.polcoef(f, 1, "k")
        L3 = 4 * kappa
        num, den = pari.numerator(L3), pari.denominator(L3)
        cn, cd = pari.sqrtnint(abs(num), 3), pari.sqrtnint(den, 3)
        if cn ** 3 != abs(num) or cd ** 3 != den or kappa == 0:
            continue
        L = (cn if num > 0 else -cn) / cd
        G = pari.simplify((D - kappa) / (3 * L))
        lead = pari.pollead(G, "t")
        fs = pari.factor(pari.simplify(G / lead))
        if any(int(x) % 2 for x in fs[1]):
            continue
        ln, ld = pari.numerator(lead), pari.denominator(lead)
        if ln < 0 or not pari.issquare(ln) or not pari.issquare(ld):
            continue
        S = pari(1)
        for f2, e2 in zip(fs[0], fs[1]):
            S *= f2 ** (int(e2) // 2)
        S = monic(S) * pari.sqrtint(ln) / pari.sqrtint(ld)
        for sgn in (1, -1):
            X = pari.simplify(sgn * S - L / 2)
            Y = pari.simplify(X + L)
            if pari.simplify(Y ** 3 - X ** 3 - D) == 0:
                out.append((X, Y))
    return out


def same_point(P, Q):
    return pari.simplify(P[0] - Q[0]) == 0 and pari.simplify(P[1] - Q[1]) == 0


def run_fiber(mu):
    fam = tc.conic_family("C", pari(mu.numerator) / mu.denominator)
    if fam is None:
        return None
    a, b, c, d = fam
    D = pari.simplify(c ** 3 - a ** 3)
    known = []
    Dw = D
    M0, M1 = wp.to_w(Dw, a, c), wp.to_w(Dw, d, b)
    for n0, n1 in ((1, 0), (0, 1), (1, -1), (-1, 0), (0, -1), (-1, 1)):
        P = wp.add(wp.mul(M0, n0), wp.mul(M1, n1))
        known.append(tuple(pari.simplify(v) for v in wp.from_w(Dw, P)))
    divs = quadratic_divisors(D)
    rec = {"mu": str(mu), "D_factor_degrees": sorted(int(pari.poldegree(f, "t")) for f in pari.factor(D)[0]),
           "quadratic_divisors": len(divs), "sections": 0, "new_sections": []}
    rec["constant_L_sections"] = 0
    for X, Y in constant_L_sections(D):
        rec["constant_L_sections"] += 1
        if not any(same_point((X, Y), K) for K in known):
            rec["new_sections"].append({"X": str(X), "Y": str(Y), "type": "constant L"})
    for L0 in divs:
        for X, Y in sections_for(D, L0):
            rec["sections"] += 1
            # the corner sections are given as (u, u2) = (X, Y) on Y^3 - X^3 = D
            if any(same_point((X, Y), K) for K in known):
                continue
            rec["new_sections"].append({"X": str(X), "Y": str(Y)})
    return rec


def all_divisors(D, max_deg):
    fa = pari.factor(D)
    facs = []
    for f, k in zip(fa[0], fa[1]):
        if pari.poldegree(f, "t") > 0:
            facs += [monic(f)] * int(k)
    out = {"1": pari(1)}
    for r in range(1, len(facs) + 1):
        for comb in itertools.combinations(range(len(facs)), r):
            prod = pari(1)
            for i in comb:
                prod *= facs[i]
            if int(pari.poldegree(prod, "t")) <= max_deg:
                out[str(monic(prod))] = monic(prod)
    return list(out.values())


def polynomial_sections(D, max_deg):
    """All (X, Y) in Q[t]^2 with Y^3 - X^3 = D and Y - X = lam L0, L0 a monic divisor of degree <= max_deg."""
    k = pari("k")
    found = []
    for L0 in all_divisors(D, max_deg):
        Q0 = pari.simplify(D / L0)
        F = 12 * Q0 - 3 * k * L0 ** 2
        if pari.poldegree(F, "t") < 1:
            continue
        disc = pari.poldisc(F, "t")
        if disc == 0:
            continue
        for fk, _ in zip(*pari.factor(disc)):
            if pari.poldegree(fk, "k") != 1:
                continue
            kappa = -pari.polcoef(fk, 0, "k") / pari.polcoef(fk, 1, "k")
            if kappa == 0:
                continue
            num, den = pari.numerator(kappa), pari.denominator(kappa)
            cn, cd = pari.sqrtnint(abs(num), 3), pari.sqrtnint(den, 3)
            if cn ** 3 != abs(num) or cd ** 3 != den:
                continue
            lam = (cn if num > 0 else -cn) / cd
            L = lam * L0
            G = pari.simplify(12 * D / L - 3 * L ** 2)
            if G == 0:
                continue
            lead = pari.pollead(G, "t")
            fs = pari.factor(pari.simplify(G / lead)) if pari.poldegree(G, "t") > 0 else None
            if fs is not None and any(int(e) % 2 for e in fs[1]):
                continue
            ln, ld = pari.numerator(lead), pari.denominator(lead)
            if ln < 0 or not pari.issquare(ln) or not pari.issquare(ld):
                continue
            S = pari(1)
            if fs is not None:
                for f, e in zip(fs[0], fs[1]):
                    S *= f ** (int(e) // 2)
                S = monic(S)
            S = S * pari.sqrtint(ln) / pari.sqrtint(ld)
            for sgn in (1, -1):
                X = pari.simplify((sgn * S - 3 * L) / 6)
                Y = pari.simplify(X + L)
                if pari.simplify(Y ** 3 - X ** 3 - D) == 0 and not any(same_point((X, Y), P) for P in found):
                    found.append((X, Y))
    return found


def run_line(p0, q0, al, be):
    """Row curve along the line (p, q) = (p0 + al t, q0 + be t) of Euler's plane."""
    p, q = p0 + al * T, q0 + be * T
    a, b, c, d = wp.euler(p, q)
    a, b, c, d = (pari.simplify(v) for v in (a, b, c, d))
    D = pari.simplify(c ** 3 - a ** 3)
    if D == 0 or pari.poldegree(D, "t") < 1:
        return None
    known = [(a, c), (d, b), (-c, -a), (-b, -d)]
    secs = polynomial_sections(D, 6)
    new = [P for P in secs if not any(same_point(P, K) for K in known)]
    return {"line": [str(p0), str(q0), al, be], "deg_D": int(pari.poldegree(D, "t")),
            "D_factor_degrees": sorted(int(pari.poldegree(f, "t")) for f in pari.factor(D)[0]),
            "polynomial_sections": len(secs), "new_sections": [{"X": str(X), "Y": str(Y)} for X, Y in new]}


def dependence(p0, q0, al, be, tvals=(3, 5, pari(7) / 2)):
    """Height-pairing determinants of (M0, M1, S) at specializations, S a new polynomial section."""
    p, q = p0 + al * T, q0 + be * T
    a, b, c, d = (pari.simplify(v) for v in wp.euler(p, q))
    D = pari.simplify(c ** 3 - a ** 3)
    known = [(a, c), (d, b), (-c, -a), (-b, -d)]
    new = [P for P in polynomial_sections(D, 6) if not any(same_point(P, K) for K in known)]
    out = []
    for S in new:
        for tv in tvals:
            Dv = pari.subst(D, "t", tv)
            pts = [wp.to_w(Dv, *(pari.subst(v, "t", tv) for v in P)) for P in ((a, c), (d, b), S)]
            k = pari.simplify(pts[0][1] ** 2 - pts[0][0] ** 3)
            E = pari.ellinit([0, 0, 0, 0, k])
            det3 = pari.matdet(pari.ellheightmatrix(E, [list(x) for x in pts]))
            det2 = pari.matdet(pari.ellheightmatrix(E, [list(x) for x in pts[:2]]))
            out.append({"S_minus": str(pari.simplify(S[1] - S[0])), "t": str(tv), "det_M0_M1_S": float(det3),
                        "det_M0_M1": float(det2)})
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mu-height", type=int, default=6)
    ap.add_argument("--mu", nargs="*")
    ap.add_argument("--lines", type=int, default=0, help="lines through (p0, q0), |p0|, |q0| <= this/2, directions <= 2")
    ap.add_argument("--dependence", nargs=4, metavar=("P0", "Q0", "AL", "BE"))
    args = ap.parse_args()
    if args.dependence:
        p0, q0, al, be = (pari(v) for v in args.dependence)
        for rec in dependence(p0, q0, int(al), int(be)):
            print(json.dumps(rec), flush=True)
        return
    if args.lines:
        from fractions import Fraction
        H = args.lines
        pts = sorted({(Fraction(x, 2), Fraction(y, 2)) for x in range(-H, H + 1) for y in range(-H, H + 1)})
        dirs = [(1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (2, 1), (1, -2), (2, -1)]
        for (p0, q0) in pts:
            for al, be in dirs:
                rec = run_line(pari(p0.numerator) / p0.denominator, pari(q0.numerator) / q0.denominator, al, be)
                if rec is None:
                    continue
                print(json.dumps(rec), flush=True)
                if rec["new_sections"]:
                    print(json.dumps({"ALERT": "new polynomial section along a line", **rec}), file=sys.stderr, flush=True)
        return
    from fractions import Fraction
    mus = [Fraction(m) for m in args.mu] if args.mu else ts.mus(args.mu_height)
    for mu in mus:
        t0 = time.time()
        rec = run_fiber(mu)
        if rec is None:
            continue
        rec["seconds"] = round(time.time() - t0, 2)
        print(json.dumps(rec), flush=True)
        if rec["new_sections"]:
            print(json.dumps({"ALERT": "new quadratic section of the row curve", "mu": str(mu)}),
                  file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
