#!/usr/bin/env python3
"""Twisted cubics on Euler's surface a^3 + b^3 = c^3 + d^3 and the row curves over them.

Euler's parametrization (WitnessTripleContact.lean: aE, bE, cE, dE) is a quartic map from the (p : q : r)
plane with the rational simple base point Q0 = (1 : 0 : 1).  A line through Q0, (p, q) = (1 + L s, s),
therefore maps to a rational curve of degree 3 (a twisted cubic) with cells (cells(), u = 1)

    a = (8 - (L-1)^3) s^2 - 3 (L-1)^2 s - 3 (L-1),   b = ((L+1)^3 + 8) s^2 + 3 (L+1)^2 s + 3 (L+1),
    c = -(L^2+3)^2 s^3 - 4L(L^2+3) s^2 - 6(L^2+1) s - 3(L-1),
    d = (L^2+3)^2 s^3 + 4L(L^2+3) s^2 + 6(L^2+1) s + 3(L+1),

and a^3 + b^3 = c^3 + d^3 identically in (L, s) (WitnessTwistedCubic.lean, `pencil_rect`).

Over Q(s) the row curve E: Y^3 - X^3 = c^3 - a^3 has deg D = 9; its elliptic surface has chi = 3,
rho <= 30 and rank E(Qbar(s)) <= 10, against the 4 given by M0 = (a, c), M1 = (d, b) and their zeta-images.
A further section is a new corner-type family.  Options (all computational, not proofs):

  --info L ...         cells, factorizations of D_row and D_col, positivity samples;
  --ranks L ... --s0   2-descent rank bounds (PARI ellrank) of the row and column curves at s0;
  --scan-lines H       every slope of height <= H: stop when each curve has two s0 with bound 2.  This is
                       consistent with generic rank 2 but proves nothing about it (no specialization
                       is certified injective); --lines L ... rescans given slopes with more s0;
  --genus-table L      genus of the cube cover and positivity of every lattice pair (coefficients <= 2);
  --sieve-lowest HL T  cube sieve of the genus-13 pairs over slopes of height HL at s-height T;
  --rect-sieve HL HS   rectangle-product Mordell-Weil sieve (witness_search_rectangle_product.process)
                       on the positive pencil rectangles not covered by the r4000 and seeds runs;
  --example X1 Y1 X2 Y2  positive eight-cube grid with a row independent of M0, M1 on that rectangle.

Run:  /tmp/wss-venv/bin/python -B witness_search_twisted_cubic.py --scan-lines 8
      /tmp/wss-venv/bin/python -B witness_search_twisted_cubic.py --rect-sieve 8 10 --points 2000
"""

import argparse
import json
import sys
import time
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)


def cells(L):
    """(a, b, c, d) in Q[s] on the line (p, q) = (1 + L s, s), divided by s and by their content."""
    Lq = pari(L.numerator) / L.denominator
    s = pari("s")
    a = (8 - (Lq - 1) ** 3) * s ** 2 - 3 * (Lq - 1) ** 2 * s - 3 * (Lq - 1)
    b = ((Lq + 1) ** 3 + 8) * s ** 2 + 3 * (Lq + 1) ** 2 * s + 3 * (Lq + 1)
    c = -(Lq ** 2 + 3) ** 2 * s ** 3 - 4 * Lq * (Lq ** 2 + 3) * s ** 2 - 6 * (Lq ** 2 + 1) * s - 3 * (Lq - 1)
    d = (Lq ** 2 + 3) ** 2 * s ** 3 + 4 * Lq * (Lq ** 2 + 3) * s ** 2 + 6 * (Lq ** 2 + 1) * s + 3 * (Lq + 1)
    g = pari.content(pari.Vec([pari.content(f) for f in (a, b, c, d)]))
    return [pari.simplify(f / g) for f in (a, b, c, d)]


def value(f, s0):
    return Fraction(str(pari.subst(f, "s", pari(s0.numerator) / s0.denominator)))


def sixth_free_k(D):
    """y^2 = x^3 + k model of Y^3 - X^3 = D (k = -432 D^2), sixth powers removed, as an integer."""
    k0 = -432 * D.numerator ** 2 * D.denominator ** 4
    fa = pari.factor(abs(k0))
    k = 1 if k0 > 0 else -1
    for i in range(int(pari.matsize(fa)[0])):
        k *= int(fa[i, 0]) ** (int(fa[i, 1]) % 6)
    return k


def info(L):
    a, b, c, d = cells(L)
    Drow, Dcol = pari.simplify(c ** 3 - a ** 3), pari.simplify(d ** 3 - a ** 3)
    out = {"L": str(L), "a": str(a), "b": str(b), "c": str(c), "d": str(d),
           "identity": pari.simplify(a ** 3 + b ** 3 - c ** 3 - d ** 3) == 0}
    for name, Dp in (("row", Drow), ("col", Dcol)):
        fa = pari.factor(Dp)
        out[f"D_{name}_degree"] = int(pari.poldegree(Dp, "s"))
        out[f"D_{name}_factors"] = [[str(fa[i, 0]), int(fa[i, 1])] for i in range(int(pari.matsize(fa)[0]))]
    # positivity: sample s in (-5, 5)
    pos = []
    for k in range(-500, 501):
        s0 = Fraction(k, 100)
        v = [value(f, s0) for f in (a, b, c, d)]
        if all(x > 0 for x in v) and len(set(v)) == 4:
            pos.append(float(s0))
    out["positive_rectangle_samples"] = len(pos)
    out["positive_range"] = [min(pos), max(pos)] if pos else None
    return out


def ranks(L, s_values):
    a, b, c, d = cells(L)
    for s0 in s_values:
        va, vb, vc, vd = (value(f, s0) for f in (a, b, c, d))
        rec = {"L": str(L), "s0": str(s0), "rect": [str(x) for x in (va, vb, vc, vd)]}
        for name, Dv in (("row", vc ** 3 - va ** 3), ("col", vd ** 3 - va ** 3)):
            if Dv == 0:
                rec[name] = "degenerate"
                continue
            k = sixth_free_k(Dv)
            t0 = time.time()
            r = pari.ellrank(pari.ellinit([0, 0, 0, 0, k]))
            rec[name] = {"k_digits": len(str(abs(k))), "rank_lower": int(r[0]), "rank_upper": int(r[1]),
                         "seconds": round(time.time() - t0, 1)}
        print(json.dumps(rec), flush=True)


SCAN_S0 = [Fraction(x) for x in ("1", "-1", "2", "-2", "1/2", "-1/2", "3", "-3", "1/3", "-1/3")]
# second stage for lines the first ten values leave open: every s0 = m/n, |m| <= 6, n <= 4
CLOSE_S0 = sorted({Fraction(m, n) for n in range(1, 5) for m in range(-6, 7) if m} - set(SCAN_S0),
                  key=lambda x: (max(abs(x.numerator), x.denominator), x))


def pencil_rectangles(HL, HS, skip_rects, min_root):
    """Positive primitive integer rectangles (x1, y1, x2, y2) of the lines L, |num|, den <= HL, at
    s0 = m/n, |m|, n <= HS, with largest root > min_root and not in skip_rects, by largest root."""
    import math
    import witness_search_rectangle_product as rp
    found = {}
    Ls = {Fraction(p, q) for q in range(1, HL + 1) for p in range(-HL, HL + 1)} - {Fraction(3), Fraction(-3)}
    for L in sorted(Ls, key=lambda x: (max(abs(x.numerator), x.denominator), x)):
        cs = cells(L)
        for n in range(1, HS + 1):
            for m in range(-HS, HS + 1):
                if m == 0 or math.gcd(m, n) != 1:
                    continue
                s0 = Fraction(m, n)
                v = [value(f, s0) for f in cs]
                if not all(x > 0 for x in v) or len(set(v)) < 4:
                    continue
                den = 1
                for x in v:
                    den = den * x.denominator // math.gcd(den, x.denominator)
                A, B, C, Dd = (int(x * den) for x in v)
                rect, _ = rp.canonical_rectangle(A, C, Dd, B)
                if rect[1] <= min_root or rect in skip_rects:
                    continue
                found.setdefault(rect, (str(L), str(s0)))
    return sorted(found.items(), key=lambda kv: (kv[0][1], kv[0]))


def _process_child(rect, ns, conn):
    import witness_search_rectangle_product as rp
    try:
        conn.send(rp.process(rect, ns, rp.POOL))
    except Exception as exc:  # recorded, not fatal for the run
        conn.send(({"rect": list(rect), "error": repr(exc)}, []))
    conn.close()


def rect_sieve(HL, HS, limit, points, out_path, timeout=0):
    """The Mordell-Weil sieve of witness_search_rectangle_product.py (full E_D(Q) x E_H(Q) boxes,
    every independent row and column at the specialization) on positive pencil rectangles that the
    r4000 run (largest root <= 4000) and the seeds run did not cover.  One rectangle at a time; with
    --timeout each runs in a forked child and a rectangle over the limit is recorded as a timeout
    (and retried by a later run).  Resumes from the completed records of out_path."""
    import argparse as _ap
    import multiprocessing as mp
    import witness_search_rectangle_product as rp
    skip = set()
    with open("witness_search_rectangle_product.seeds.jsonl") as fh:
        skip.update(tuple(json.loads(line)["rect"]) for line in fh if line.strip())
    done = set()
    try:
        with open(out_path) as fh:
            for line in fh:
                if line.startswith("{"):
                    r = json.loads(line)
                    if "timeout" not in r and "error" not in r:
                        done.add(tuple(r["rect"]))
    except FileNotFoundError:
        pass
    jobs = pencil_rectangles(HL, HS, skip, 4000)
    print(json.dumps({"jobs": len(jobs), "already_done": len(done)}), flush=True)
    ns = _ap.Namespace(points=points, primes=40, control=False, control_exact=60)
    ctx = mp.get_context("fork")
    with open(out_path, "a") as out:
        for rect, (L, s0) in jobs[:limit] if limit else jobs:
            if rect in done:
                continue
            if timeout:
                recv, send = ctx.Pipe(duplex=False)
                child = ctx.Process(target=_process_child, args=(rect, ns, send))
                t0 = time.time()
                child.start()
                send.close()
                if recv.poll(timeout):
                    record, hits = recv.recv()
                    child.join()
                else:
                    child.terminate()
                    child.join()
                    record, hits = {"rect": list(rect), "timeout": timeout,
                                    "seconds": round(time.time() - t0, 1)}, []
                recv.close()
            else:
                record, hits = rp.process(rect, ns, rp.POOL)
            record.update(L=L, s0=s0, hits=hits)
            out.write(json.dumps(record) + "\n")
            out.flush()


def rank_upper(Dv):
    r = pari.ellrank(pari.ellinit([0, 0, 0, 0, sixth_free_k(Dv)]))
    return int(r[0]), int(r[1])


def scan_lines(H, only=None):
    """Every slope L = p/q with |p|, q <= H (L != +-3, where a or b drops degree), or the slopes `only`:
    rank upper bounds of the row and column curves at the s0 of SCAN_S0, then CLOSE_S0, until each curve
    has two s0 with upper bound 2.  A line whose row or column curve never reaches that is a candidate
    for an extra section over Q(s)."""
    Ls = only or sorted({Fraction(p, q) for q in range(1, H + 1) for p in range(-H, H + 1)}
                        - {Fraction(3), Fraction(-3)}, key=lambda x: (max(abs(x.numerator), x.denominator), x))
    for L in Ls:
        a, b, c, d = cells(L)
        rec = {"L": str(L), "row": [], "col": []}
        for s0 in SCAN_S0 + CLOSE_S0:
            va, vb, vc, vd = (value(f, s0) for f in (a, b, c, d))
            for name, Dv in (("row", vc ** 3 - va ** 3), ("col", vd ** 3 - va ** 3)):
                if Dv == 0 or sum(1 for lo, up, _ in rec[name] if up <= 2) >= 2:
                    continue
                lo, up = rank_upper(Dv)
                rec[name].append((lo, up, str(s0)))
            if all(sum(1 for lo, up, _ in rec[n] if up <= 2) >= 2 for n in ("row", "col")):
                break
        rec["closed"] = {n: sum(1 for lo, up, _ in rec[n] if up <= 2) >= 2 for n in ("row", "col")}
        rec["candidate"] = not all(rec["closed"].values())
        print(json.dumps(rec), flush=True)


def lattice_family(L, row, col):
    """Cells and ninth value of the pair (row: n0 M0 + n1 M1, col: m0 M0' + m1 M1') over the line L."""
    import witness_search_parametric as wp
    a, b, c, d = cells(L)
    D, H = c ** 3 - a ** 3, d ** 3 - a ** 3
    P = wp.add(wp.mul(wp.to_w(D, a, c), row[0]), wp.mul(wp.to_w(D, d, b), row[1]))
    Q = wp.add(wp.mul(wp.to_w(H, a, d), col[0]), wp.mul(wp.to_w(H, c, b), col[1]))
    if P is None or Q is None or P[0] == 0 or Q[0] == 0:
        return None
    u, u2 = (pari.simplify(v) for v in wp.from_w(D, P))
    s, s2 = (pari.simplify(v) for v in wp.from_w(H, Q))
    return [a, c, s, d, b, s2, u, u2], pari.simplify(u ** 3 + s ** 3 - a ** 3)


def cube_genus(N):
    """Genus of z^3 = N(s) over Qbar(s): (number of branch points) - 2."""
    r = 0
    num, den = pari.numerator(N), pari.denominator(N)
    for f in (num, den):
        if pari.poldegree(f, "s") <= 0:
            continue
        fa = pari.factor(f)
        for i in range(int(pari.matsize(fa)[0])):
            if int(fa[i, 1]) % 3:
                r += int(pari.poldegree(fa[i, 0], "s"))
    if (int(pari.poldegree(den, "s")) - int(pari.poldegree(num, "s"))) % 3:
        r += 1
    return r - 2


def genus_table(L, coeff=2):
    """Every lattice pair with coefficients <= coeff over the line L: genus of the cube cover,
    identically repeated cells, and positive sample points s = k/200, |k| <= 1000."""
    import itertools
    pairs = [(x, y) for x in range(-coeff, coeff + 1) for y in range(-coeff, coeff + 1) if (x, y) != (0, 0)]
    out = []
    for row, col in itertools.product(pairs, pairs):
        fam = lattice_family(L, row, col)
        if fam is None:
            continue
        cs, N = fam
        rep = any(pari.simplify(cs[i] - cs[j]) == 0 or pari.simplify(cs[i] + cs[j]) == 0
                  for i in range(8) for j in range(i + 1, 8))
        pos = 0
        for k in range(-1000, 1001):
            s0 = pari(k) / 200
            try:
                vals = [pari.subst(f, "s", s0) for f in cs + [N]]
            except Exception:
                continue
            if all(v > 0 for v in vals):
                pos += 1
        out.append({"L": str(L), "row": row, "col": col, "genus": cube_genus(N), "repeated_cells": rep,
                    "positive_samples": pos})
    out.sort(key=lambda r: (r["repeated_cells"], r["positive_samples"] == 0, r["genus"]))
    for r in out:
        print(json.dumps(r), flush=True)


def sieve_lowest(HL, T, pairs=(((1, 1), (-1, 1)), ((1, 1), (1, -1)))):
    """Cube sieve (witness_search_fresh_family.sieve / exact) of the lowest-genus positive lattice
    pairs (genus 13: row M0 + M1, column +-(M0' - M1')) over every line of slope height <= HL, at every
    s of height <= T (and s = oo)."""
    import witness_search_fresh_family as ff
    Ls = sorted({Fraction(p, q) for q in range(1, HL + 1) for p in range(-HL, HL + 1)} - {Fraction(3), Fraction(-3)},
                key=lambda x: (max(abs(x.numerator), x.denominator), x))
    t = pari("t")
    for L in Ls:
        for row, col in pairs:
            fam_s = lattice_family(L, row, col)
            if fam_s is None:
                continue
            cs = [pari.substpol(f, "s", t) for f in fam_s[0]]
            N = pari.substpol(fam_s[1], "s", t)
            num, den = pari.numerator(N), pari.denominator(N)
            fn, cn = ff.int_coeffs(num)
            fd, cd = ff.int_coeffs(den)
            fam = {"cells": cs, "N": N, "fn": fn, "fd": fd, "dn": len(fn) - 1, "dd": len(fd) - 1, "K": cn / cd}
            t0 = time.time()
            tested, surv = ff.sieve(fam, T)
            checked = [ff.exact(fam, m, n) for m, n in surv]
            kinds = {}
            for h in checked:
                kinds[ff.survivor_kind(h)] = kinds.get(ff.survivor_kind(h), 0) + 1
            hits = [h for h in checked if h and h["ninth_cube"]]
            for h in hits:
                if h["distinct"] and h["positive"]:
                    print(json.dumps({"ALERT": "nine distinct positive cubes", "L": str(L), **h}), file=sys.stderr, flush=True)
            print(json.dumps({"L": str(L), "row": row, "col": col, "genus": cube_genus(fam_s[1]),
                              "tested": tested, "survivors": len(surv), "survivor_kinds": kinds,
                              "cube_hits": hits, "seconds": round(time.time() - t0, 1)}), flush=True)


def third_row_example(rect, box=2):
    """A positive eight-cube grid on the rectangle whose new row is a point of E_D(Q) independent of
    M0 = (x1, x2) and M1 = (y2, y1) (an extra generator of this specialization), with the first prime
    p = 1 (mod 3) at which its ninth value is not a cube."""
    import itertools
    import witness_search_rectangle_product as rp
    x1, y1, x2, y2 = rect
    D, H = x2 ** 3 - x1 ** 3, y2 ** 3 - x1 ** 3
    ED, BD, _, _, rD, _ = rp.mordell_weil(D, [(x1, x2), (y2, y1)])
    EH, BH, _, _, rH, _ = rp.mordell_weil(H, [(x1, y2), (x2, y1)])
    marked = [rp.pari_point(*rp.to_weierstrass(D, x1, x2)), rp.pari_point(*rp.to_weierstrass(D, y2, y1))]

    def points(E, B, d, forbid):
        out = []
        for v in itertools.product(range(-box, box + 1), repeat=len(B)):
            P = pari([0])
            for c, G in zip(v, B):
                if c:
                    P = pari.elladd(E, P, pari.ellmul(E, G, c))
            if int(pari.length(P)) == 1 or P[0] == 0:
                continue
            X, Y = rp.from_weierstrass(d, rp.frac(P[0]), rp.frac(P[1]))
            if X > 0 and Y > 0 and X not in forbid and Y not in forbid:
                out.append((max(X.numerator, X.denominator, Y.numerator, Y.denominator), X, Y, P))
        return sorted(out, key=lambda r: r[0])

    rows = [r for r in points(ED, BD, D, {x1, x2, y2, y1})
            if float(pari.matdet(pari.ellheightmatrix(ED, marked + [r[3]]))) > 1e-6]
    cols = points(EH, BH, H, {x1, x2, y2, y1})
    for _, u, u2, P in rows:
        for _, s, s2, Q in cols:
            N = u ** 3 + s ** 3 - Fraction(x1) ** 3
            cells = [Fraction(x1), Fraction(x2), s, Fraction(y2), Fraction(y1), s2, u, u2]
            if N <= 0 or len({c ** 3 for c in cells} | {N}) < 9:
                continue
            v = N.numerator * N.denominator ** 2
            p = next(p for p in range(7, 10 ** 6, 6) if all(p % q for q in range(2, int(p ** 0.5) + 1))
                     and v % p and pow(v, (p - 1) // 3, p) != 1)
            det = float(pari.matdet(pari.ellheightmatrix(ED, marked + [P])))
            return {"rect": list(rect), "rank_row": rD, "rank_col": rH, "cells": [str(c) for c in cells],
                    "ninth": str(N), "obstruction_prime": p, "row_height_det_with_M0_M1": det}
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--example", nargs=4, type=int, metavar=("X1", "Y1", "X2", "Y2"),
                    help="positive eight-cube grid with an independent third row on this rectangle")
    ap.add_argument("--info", nargs="*")
    ap.add_argument("--ranks", nargs="*")
    ap.add_argument("--s0", nargs="*", default=["1", "-1", "2", "1/2"])
    ap.add_argument("--scan-lines", type=int, default=0, help="height H of the slopes L to scan")
    ap.add_argument("--lines", nargs="*", help="with --scan-lines 0: scan only these slopes")
    ap.add_argument("--rect-sieve", nargs=2, type=int, metavar=("HL", "HS"),
                    help="Mordell-Weil sieve on positive pencil rectangles of slope height HL, s-height HS")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--points", type=int, default=1200)
    ap.add_argument("--out", default="witness_search_twisted_cubic.rect_sieve.jsonl")
    ap.add_argument("--timeout", type=int, default=0, help="seconds per rectangle (forked child), 0 = none")
    ap.add_argument("--genus-table", help="slope L: genus and positivity of every lattice pair with coefficients <= 2")
    ap.add_argument("--sieve-lowest", nargs=2, type=int, metavar=("HL", "T"),
                    help="cube sieve of the genus-13 lattice pairs over slopes of height HL, s-height T")
    args = ap.parse_args()
    if args.sieve_lowest:
        sieve_lowest(*args.sieve_lowest)
        return
    if args.genus_table:
        genus_table(Fraction(args.genus_table))
        return
    if args.example:
        print(json.dumps(third_row_example(tuple(args.example))), flush=True)
        return
    if args.rect_sieve:
        rect_sieve(*args.rect_sieve, args.limit, args.points, args.out, args.timeout)
        return
    if args.scan_lines or args.lines:
        scan_lines(args.scan_lines, [Fraction(x) for x in args.lines] if args.lines else None)
        return
    if args.info:
        for L in args.info:
            print(json.dumps(info(Fraction(L))), flush=True)
    if args.ranks:
        for L in args.ranks:
            ranks(Fraction(L), [Fraction(x) for x in args.s0])


if __name__ == "__main__":
    main()
