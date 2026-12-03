#!/usr/bin/env python3
"""Deep sieve of the next positive corner-type families on the ellipse fibers (sections with denominators).

On a corner fiber mu (rectangle a, b, c, d quadratic in t, bundle C) every Q(t)-section of the row curve
Y^3 - X^3 = c^3 - a^3 is n0 M0 + n1 M1 and every column section is m0 M0' + m1 M1'
(witness_search_row_k3.py: rho = 18 on all fibers of mu-height <= 8, then saturation by heights; this is
computational).  So the corner-type eight-cube families on a fiber are the pairs (n0, n1; m0, m1).  The
genus-4 family (1, -1; 1, -1) and its sign variants were sieved to height 4000 in §8
(witness_search_triple_contact_sieve.py) and every combination with coefficients <= 2 only to t-height 12
(§3).  Here the positive-capable pairs of the next genera, which use the sections with denominators
2 M1 - M0 (height 4) and 2 M1, 2 (M0 - M1) (height 16/3), are sieved deeply:

    genus 16: (-1, 2; 1, -1), (1, -2; 1, -1), (1, -1; -1, 2), (1, -1; 1, -2)
    genus 22: (0, 2; 1, -1), (2, -2; 1, -1), (1, -1; 0, 2), (1, -1; 2, -2)

For each fiber and pair the script forms the ninth value N = u^3 + s^3 - a^3 = num/den, reports the genus
of the cube curve z^3 = N (cyclic triple cover: g = r - 2, r = number of geometric zeros and poles of
order not divisible by 3), counts the box points with all nine values positive (floating point), tests
every point t = m/n of height <= --t-height (|m| <= T, 1 <= n <= T, gcd 1, and t = oo) for N being a cube
modulo 24 primes p = 1 (mod 3), and checks survivors exactly (ALERT on nine distinct positive cubes;
survivor_kinds counts cube points with repeated cells, poles of the sections, zeros and non-cubes).
Positive eight-cube examples (eight distinct positive cells, positive non-cube ninth value) are saved
with the first prime p = 1 (mod 3) at which the ninth value is not a cube.  --genus-table MU lists every
pair with coefficients <= 2 on one fiber; --pairs-jsonl sieves the positive-capable pairs of such a table.

This is a finite computational exploration (not kernel-checked); WitnessFreshFamily.lean proves the
section identities, a height-40 box for the family (-1, 2; 1, -1) and certifies one saved example.

Run:  /tmp/wss-venv/bin/python -B witness_search_fresh_family.py --mu-height 8 --t-height 300
      /tmp/wss-venv/bin/python -B witness_search_fresh_family.py --genus-table 3/4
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
import witness_search_triple_contact_sieve as ts

pari = wp.pari
PAIRS = [((-1, 2), (1, -1)), ((1, -2), (1, -1)), ((1, -1), (-1, 2)), ((1, -1), (1, -2)),
         ((0, 2), (1, -1)), ((2, -2), (1, -1)), ((1, -1), (0, 2)), ((1, -1), (2, -2))]
PRIMES = [p for p in range(1009, 40000, 2) if p % 3 == 1 and all(p % q for q in range(3, int(p ** 0.5) + 1, 2))][:24]
CUBES = {}
for _p in PRIMES:
    _t = np.zeros(_p, dtype=bool)
    _r = np.arange(_p, dtype=np.int64)
    _t[(_r * _r % _p) * _r % _p] = True
    CUBES[_p] = _t
icbrt = ts.icbrt


def int_coeffs(f):
    """Primitive integer coefficients (increasing degree) and the rational content of f in Q[t]."""
    cont = pari.content(f)
    g = pari.simplify(f / cont)
    return [int(pari.polcoef(g, i, "t")) for i in range(int(pari.poldegree(g, "t")) + 1)], Fraction(str(cont))


def cube_cover_genus(num, den):
    """Genus of z^3 = num/den over Qbar(t): r - 2 with r the branch points (t = oo included)."""
    r = 0
    for f in (num, den):
        fa = pari.factor(f)
        for i in range(int(pari.matsize(fa)[0])):
            if int(fa[i, 1]) % 3:
                r += int(pari.poldegree(fa[i, 0], "t"))
    if (int(pari.poldegree(den, "t")) - int(pari.poldegree(num, "t"))) % 3:
        r += 1
    return r - 2


def family(mu, row, col):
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
    u, u2 = (pari.simplify(v) for v in wp.from_w(D, P))
    s, s2 = (pari.simplify(v) for v in wp.from_w(H, Q))
    N = pari.simplify(u ** 3 + s ** 3 - a ** 3)
    num, den = pari.numerator(N), pari.denominator(N)
    fn, cn = int_coeffs(num)
    fd, cd = int_coeffs(den)
    return {"cells": [a, c, s, d, b, s2, u, u2], "N": N, "fn": fn, "fd": fd, "dn": len(fn) - 1,
            "dd": len(fd) - 1, "K": cn / cd, "genus": cube_cover_genus(num, den)}


def box(T):
    """Every point of P^1(Q) of height <= T once: (m, n) coprime, n >= 1, |m| <= T; and oo = (1, 0)."""
    for n in range(0, T + 1):
        ms = np.arange(-T, T + 1, dtype=np.int64)
        ms = ms[(np.gcd(ms, n) == 1) & ((n >= 1) | (ms == 1))]
        yield n, ms


def sieve(fam, T):
    """N(m/n) = K Fn(m, n)/Fd(m, n) n^(dd - dn); it is a cube iff K Fn Fd^2 n^e is (e = dd - dn mod 3)."""
    fn, fd, dn, dd, K = fam["fn"], fam["fd"], fam["dn"], fam["dd"], fam["K"]
    Kc = K.numerator * K.denominator ** 2
    e = (dd - dn) % 3
    tested, survivors = 0, []
    for n, ms in box(T):
        tested += len(ms)
        for p in PRIMES:
            if len(ms) == 0:
                break
            mp, np_ = ms % p, n % p
            vn = np.zeros(len(ms), dtype=np.int64)
            for i in range(dn, -1, -1):
                vn = (vn * mp + (fn[i] % p) * pow(np_, dn - i, p)) % p
            vd = np.zeros(len(ms), dtype=np.int64)
            for i in range(dd, -1, -1):
                vd = (vd * mp + (fd[i] % p) * pow(np_, dd - i, p)) % p
            v = vn * vd % p * vd % p * (Kc % p) % p * pow(np_, e, p) % p
            ms = ms[CUBES[p][v]]
        survivors += [(int(m), n) for m in ms]
    return tested, survivors


def positive_count(fam, T):
    """Box points (finite t) at which the eight cells and N are all positive (floating point signs;
    each polynomial is divided by its largest coefficient first so that nothing overflows)."""
    def scaled(f):
        cs = [Fraction(str(pari.polcoef(f, i, "t"))) for i in range(int(pari.poldegree(f, "t")), -1, -1)]
        top = max(abs(x) for x in cs)
        return [float(x / top) for x in cs]
    polys = [(scaled(pari.numerator(f)), scaled(pari.denominator(f))) for f in fam["cells"] + [fam["N"]]]
    count = 0
    for n, ms in box(T):
        if n == 0:
            continue
        t = ms.astype(float) / n
        ok = np.ones(len(t), dtype=bool)
        for pn, pd in polys:
            ok &= np.sign(np.polyval(pn, t)) * np.sign(np.polyval(pd, t)) > 0
        count += int(ok.sum())
    return count


def at_infinity(f, k):
    """Value at t = oo of f / t^k (cells: k = 2, ninth value: k = 6)."""
    num, den = pari.numerator(f), pari.denominator(f)
    dn, dd = int(pari.poldegree(num, "t")), int(pari.poldegree(den, "t"))
    if dn - dd > k:
        raise ZeroDivisionError("pole at infinity")
    if dn - dd < k:
        return Fraction(0)
    return Fraction(str(pari.polcoef(num, dn, "t") / pari.polcoef(den, dd, "t")))


def exact(fam, m, n):
    """Exact grid at t = m/n (n = 0: t = oo, the cells scaled by 1/t^2); None at a pole."""
    try:
        if n == 0:
            vals = [at_infinity(f, 2) for f in fam["cells"]]
            Nv = at_infinity(fam["N"], 6)
        else:
            t = pari(m) / n
            vals = [Fraction(str(pari.subst(f, "t", t))) for f in fam["cells"]]
            Nv = Fraction(str(pari.subst(fam["N"], "t", t)))
    except Exception:
        return None
    z = None
    if Nv != 0:
        zn, zd = icbrt(abs(Nv.numerator)), icbrt(Nv.denominator)
        if zn ** 3 == abs(Nv.numerator) and zd ** 3 == Nv.denominator:
            z = Fraction(zn if Nv > 0 else -zn, zd)
    cubes = [v ** 3 for v in vals] + [Nv]
    return {"t": f"{m}/{n}" if n else "oo", "cells": [str(v) for v in vals], "N": str(Nv),
            "ninth_cube": z is not None, "distinct": len(set(cubes)) == 9,
            "positive": all(v > 0 for v in vals) and Nv > 0}


def survivor_kind(h):
    if h is None:
        return "pole"
    if Fraction(h["N"]) == 0:
        return "ninth_zero"
    if not h["ninth_cube"]:
        return "not_cube"
    return "cube_distinct" if h["distinct"] else "cube_repeated"


def obstruction_prime(Nv):
    """First prime p = 1 (mod 3) at which the integer num(N) den(N)^2 is a nonzero non-cube."""
    v = Nv.numerator * Nv.denominator ** 2
    for p in range(7, 10 ** 5, 6):
        if all(p % q for q in range(2, int(p ** 0.5) + 1)) and v % p and pow(v, (p - 1) // 3, p) != 1:
            return p
    return None


def genus_table(mu, coeff):
    """Every pair (n0, n1; m0, m1) with |coefficients| <= coeff on the fiber mu: genus of the cube cover,
    whether two of the eight cells coincide identically, and positive box points (height <= 30)."""
    rng = range(-coeff, coeff + 1)
    rows = [(x, y) for x in rng for y in rng if (x, y) != (0, 0)]
    out = []
    for row in rows:
        for col in rows:
            fam = family(mu, row, col)
            if fam is None:
                continue
            cells = [pari.simplify(f) for f in fam["cells"]]
            repeats = any(cells[i] == cells[j] or cells[i] == -cells[j]
                          for i in range(8) for j in range(i + 1, 8))
            out.append({"mu": str(mu), "row": row, "col": col, "genus": fam["genus"],
                        "repeated_cells": repeats, "positive_points_h30": positive_count(fam, 30)})
    out.sort(key=lambda r: (r["repeated_cells"], r["positive_points_h30"] == 0, r["genus"]))
    for r in out:
        print(json.dumps(r), flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mu-height", type=int, default=4)
    ap.add_argument("--mu", nargs="*")
    ap.add_argument("--t-height", type=int, default=200)
    ap.add_argument("--examples-per-pair", type=int, default=3)
    ap.add_argument("--examples-out", default="witness_search_fresh_family.examples.jsonl")
    ap.add_argument("--genus-table", help="fiber mu: genus and positivity of every pair with coefficients <= 2")
    ap.add_argument("--pairs-jsonl", help="sieve the positive-capable pairs without repeated cells of this "
                                          "--genus-table output instead of the eight default pairs")
    args = ap.parse_args()
    if args.genus_table:
        genus_table(Fraction(args.genus_table), 2)
        return
    pairs = PAIRS
    if args.pairs_jsonl:
        with open(args.pairs_jsonl) as fh:
            recs = [json.loads(line) for line in fh if line.startswith("{")]
        pairs = [(tuple(r["row"]), tuple(r["col"])) for r in recs
                 if not r["repeated_cells"] and r["positive_points_h30"] > 0]
    mus = [Fraction(x) for x in args.mu] if args.mu else ts.mus(args.mu_height)
    examples = {}
    for mu in mus:
        for row, col in pairs:
            t0 = time.time()
            fam = family(mu, row, col)
            if fam is None:
                print(json.dumps({"mu": str(mu), "row": row, "col": col, "skip": True}), flush=True)
                continue
            tested, surv = sieve(fam, args.t_height)
            checked = [exact(fam, m, n) for m, n in surv]
            kinds = {}
            for h in checked:
                kinds[survivor_kind(h)] = kinds.get(survivor_kind(h), 0) + 1
            hits = [h for h in checked if h and h["ninth_cube"]]
            for h in hits:
                if h.get("distinct") and h.get("positive"):
                    print(json.dumps({"ALERT": "nine distinct positive cubes", "mu": str(mu), "row": row,
                                      "col": col, **h}), file=sys.stderr, flush=True)
            positives = positive_count(fam, min(args.t_height, 60))
            key = (row, col)
            if positives and len(examples.setdefault(key, [])) < args.examples_per_pair:
                for nn in range(1, 13):
                    for mm in range(-24, 25):
                        if len(examples[key]) >= args.examples_per_pair or math.gcd(mm, nn) != 1:
                            continue
                        h = exact(fam, mm, nn)
                        if h and h["positive"] and h["distinct"] and len(set(h["cells"])) == 8 and not h["ninth_cube"]:
                            h.update({"mu": str(mu), "row": row, "col": col, "genus": fam["genus"],
                                      "obstruction": {"type": "ninth value is not a rational cube",
                                                      "certificate": "num(N) den(N)^2 is a nonzero non-cube mod p",
                                                      "p": obstruction_prime(Fraction(h["N"]))}})
                            examples[key].append(h)
            print(json.dumps({"mu": str(mu), "row": row, "col": col, "genus": fam["genus"], "deg_num": fam["dn"],
                              "deg_den": fam["dd"], "positive_points_h60": positives, "tested": tested,
                              "survivors": len(surv), "survivor_kinds": kinds, "cube_hits": hits,
                              "seconds": round(time.time() - t0, 1)}), flush=True)
    with open(args.examples_out, "w") as fh:
        for key in examples:
            for ex in examples[key]:
                fh.write(json.dumps(ex) + "\n")


if __name__ == "__main__":
    main()
