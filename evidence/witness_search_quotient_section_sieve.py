#!/usr/bin/env python3
"""Specialize the sections of the quotient fibration at many rational mu and test the lift.

witness_search_quotient_sections.py builds sections P_n(mu) of Gamma_mu -> P^1_mu (Gamma_mu the
quotient cubic of the ellipse fiber a + b = mu e, origin O(mu) on the line a = b).  At a rational mu
the point P_n(mu) lifts to a rational point of the fiber, i.e. to a full nine-cube grid, exactly when

    delta(mu, w_n(mu)) = 3 (4 mu (3 w^2 - 3 mu w + mu^2) - 1)  is a rational square.

For mu = x/y in lowest terms with |x| <= X, 1 <= y <= X the script tests this modulo 40 primes and
exactly for survivors, and for each hit rebuilds the rectangle (a, b, c, d) = (w, mu - w, c, d)
(c + d = 1), the new row M0 - M1 and new column M0' - M1', and checks the nine cubes, distinctness
and positivity (ALERT on a witness).

Run:  /tmp/wss-venv/bin/python -B witness_search_quotient_section_sieve.py --sections +1 -1 --x-max 2000
"""

import argparse
import json
import math
import sys
import time
from fractions import Fraction

import numpy as np

import witness_search_parametric as wp
import witness_search_quotient_plane as qp

pari = qp.pari
PRIMES = [p for p in range(1009, 4000, 2) if all(p % q for q in range(3, int(p ** 0.5) + 1, 2))][:40]


def sections(ns):
    M, _ = qp.branch_form()
    mu, w = pari("mu"), pari("w")
    G = pari.simplify(pari.substvec(M, ["a", "b", "e"], [w, mu - w, 1]))
    g = [pari.polcoef(G, i, "w") for i in range(4)]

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
    OO = third(O, O)
    out, cur = {}, None
    for n in range(1, max(abs(k) for k in ns) + 1):
        cur = OO if cur is None else third(O, third(cur, OO))
        if n in ns:
            out[n] = cur
        if -n in ns:
            out[-n] = third(OO, cur)
    return out


def homog(poly, deg):
    return [int(pari.polcoef(poly, i, "mu")) for i in range(deg + 1)]


def grid_at(mu, w):
    a, b = w, mu - w
    disc = (4 * a ** 3 + 4 * b ** 3 - 1) / 3
    r = Fraction(math.isqrt(disc.numerator), math.isqrt(disc.denominator))
    c, d = (1 + r) / 2, (1 - r) / 2
    P = lambda x: pari(x.numerator) / x.denominator
    D, H = P(c) ** 3 - P(a) ** 3, P(d) ** 3 - P(a) ** 3
    if D == 0 or H == 0:
        return None
    M0, M1 = wp.to_w(D, P(a), P(c)), wp.to_w(D, P(d), P(b))
    N0, N1 = wp.to_w(H, P(a), P(d)), wp.to_w(H, P(c), P(b))
    R = wp.add(M0, wp.mul(M1, -1))
    C = wp.add(N0, wp.mul(N1, -1))
    if R is None or C is None or R[0] == 0 or C[0] == 0:
        return None
    u, u2 = wp.from_w(D, R)
    s, s2 = wp.from_w(H, C)
    q = lambda x: Fraction(int(pari.numerator(x)), int(pari.denominator(x)))
    u, u2, s, s2 = map(q, (u, u2, s, s2))
    N = u ** 3 + s ** 3 - a ** 3
    zn, zd = round(abs(N.numerator) ** (1 / 3)), round(N.denominator ** (1 / 3))
    z = None
    for dn in (-1, 0, 1):
        for dd in (-1, 0, 1):
            cand = Fraction(zn + dn, max(1, zd + dd)) * (1 if N >= 0 else -1)
            if cand ** 3 == N:
                z = cand
    grid = [[a, c, s], [d, b, s2], [u, u2, z]]
    cubes = [x ** 3 for row in grid[:2] for x in row] + [u ** 3, u2 ** 3, N]
    return {"mu": str(mu), "grid": [[str(x) for x in row] for row in grid], "ninth_is_cube": z is not None,
            "distinct": len(set(cubes)) == 9, "positive": z is not None and all(x > 0 for row in grid for x in row)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sections", nargs="+", type=int, default=[1, -1])
    ap.add_argument("--x-max", type=int, default=2000)
    args = ap.parse_args()
    secs = sections(args.sections)
    mu, w = pari("mu"), pari("w")
    delta = 3 * (4 * mu * (3 * w ** 2 - 3 * mu * w + mu ** 2) - 1)
    qr = {p: np.zeros(p, bool) for p in PRIMES}
    for p in PRIMES:
        qr[p][(np.arange(p, dtype=np.int64) ** 2) % p] = True
    X = args.x_max
    for n, P in secs.items():
        t0 = time.time()
        d = pari.simplify(pari.subst(delta, "w", P[0]))
        num, den = pari.numerator(d), pari.denominator(d)
        dn, dd = int(pari.poldegree(num, "mu")), int(pari.poldegree(den, "mu"))
        # delta(x/y) = num_h(x, y) y^(dd - dn) / den_h(x, y): a square iff num_h den_h y^e is, e = dn + dd mod 2
        e = (dn + dd) % 2
        cn, cd = homog(num, dn), homog(den, dd)
        tested, survivors, hits = 0, [], []
        for y in range(1, X + 1):
            xs = np.arange(-X, X + 1, dtype=np.int64)
            xs = xs[np.gcd(xs, y) == 1]
            ok = np.ones(len(xs), bool)
            for p in PRIMES:
                xm, ym = xs % p, y % p
                vn = np.zeros(len(xs), np.int64)
                for i in range(dn, -1, -1):       # sum_i cn[i] x^i y^(dn - i), Horner in x
                    vn = (vn * xm + (cn[i] % p) * pow(ym, dn - i, p)) % p
                vd = np.zeros(len(xs), np.int64)
                for i in range(dd, -1, -1):
                    vd = (vd * xm + (cd[i] % p) * pow(ym, dd - i, p)) % p
                v = vn * vd % p * (ym if e else 1) % p
                ok &= qr[p][v]
                if not ok.any():
                    break
            tested += len(xs)
            for x in xs[ok].tolist():
                m = Fraction(x, y)
                dv = pari.subst(d, "mu", pari(x) / y)
                dq = Fraction(int(pari.numerator(dv)), int(pari.denominator(dv)))
                if dq < 0 or math.isqrt(dq.numerator) ** 2 != dq.numerator or \
                        math.isqrt(dq.denominator) ** 2 != dq.denominator:
                    continue
                wv = pari.subst(P[0], "mu", pari(x) / y)
                wq = Fraction(int(pari.numerator(wv)), int(pari.denominator(wv)))
                g_ = grid_at(m, wq)
                hits.append({"mu": str(m), "w": str(wq), "grid": g_})
                if g_ and g_["ninth_is_cube"] and g_["distinct"] and g_["positive"]:
                    print(json.dumps({"ALERT": "nine-cube witness", **g_}), file=sys.stderr, flush=True)
        print(json.dumps({"section": n, "deg_num": dn, "deg_den": dd, "x_max": X, "tested": tested,
                          "hits": hits[:50], "n_hits": len(hits), "seconds": round(time.time() - t0, 1)}), flush=True)


if __name__ == "__main__":
    main()
