#!/usr/bin/env python3
"""Direct witness test for a fixed additive offset grid: is there a common translate of cubes?

For integer offsets o_kl = v_k + h_l (o_00 = 0), a witness with these offsets is a rational tau and a
scale L with every L (tau + o_kl) a positive rational cube.  Equivalently all nine tau + o_kl have one
cube class: for tau = p/q in lowest terms, (p + o_kl q)(p + o_00 q)^2 is an integer cube for every kl.
Positivity needs tau > 0 (L > 0) or tau < -max(o) (L < 0).

The script tests every tau = p/q with 1 <= q <= --q-max and |p| <= --p-max (gcd 1) modulo primes
l = 1 (mod 3) and checks survivors exactly.  --control replaces the grid by the offsets of a known
cube grid and asserts that its translate survives.

--lift uses the rectangle quotient of rectangle_quotient.md instead.  A positive cube rectangle with
horizontal gap nL and vertical gap mL gives (r, t), r = ab/(cd), t = a^3/(nL), on E(m, n):
Y^2 = X^3 + (3nX + 4nm^2)^2 with X = 4m^2 r/(r - 1)^2; r is rational iff X + m^2 is a square, so the rational
quotients lie on the genus-2 curve D(m, n): y^2 = (z^2 - m^2)^3 + n^2 (3z^2 + m^2)^2 (X = z^2 - m^2).  For each
of the nine rectangles of the grid the script lists the points of D(m, n) of height <= --height
(PARI hyperellratpoints), recovers t, tests whether t, t + 1, t + s, t + s + 1 lie in one cube class
(an actual rectangle), and tests tau = h t - o directly for all nine cubes.

Run:  /tmp/wss-venv/bin/python -B witness_search_offset_grid.py --grid 0,3,231,60,63,291,130,133,361 --q-max 3000 --p-max 3000
      /tmp/wss-venv/bin/python -B witness_search_offset_grid.py --grid 0,3,231,60,63,291,130,133,361 --lift --height 100000
"""

import argparse
import json
import math
import sys
import time

import numpy as np

PRIMES = [p for p in range(1009, 60000, 2) if p % 3 == 1 and all(p % q for q in range(3, int(p ** 0.5) + 1, 2))][:40]
CUBES = {}
for _p in PRIMES:
    t = np.zeros(_p, dtype=bool)
    r = np.arange(_p, dtype=np.int64)
    t[(r * r % _p) * r % _p] = True
    CUBES[_p] = t


def icbrt(n):
    if n < 0:
        return -icbrt(-n)
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x


def search(offs, q_max, p_max):
    o0 = offs[0]
    rest = offs[1:]
    survivors, tested = [], 0
    for q in range(1, q_max + 1):
        lo, hi = -p_max, p_max
        ps = np.arange(lo, hi + 1, dtype=np.int64)
        ps = ps[np.gcd(ps, q) == 1]
        tested += len(ps)
        for l in PRIMES:
            if len(ps) == 0:
                break
            base = (ps + o0 * q) % l
            b2 = base * base % l
            ok = np.ones(len(ps), dtype=bool)
            for o in rest:
                v = (ps + o * q) % l * b2 % l
                ok &= CUBES[l][v]
            ps = ps[ok]
        for p in ps.tolist():
            if all(icbrt((p + o * q) * (p + o0 * q) ** 2) ** 3 == (p + o * q) * (p + o0 * q) ** 2 for o in rest):
                survivors.append((p, q))
    return tested, survivors


def same_cube_class(vals):
    """All nonzero rationals in vals lie in one class of Q*/Q*^3."""
    from fractions import Fraction
    v0 = Fraction(vals[0])
    for v in vals[1:]:
        r = Fraction(v) / v0
        if r == 0 or icbrt(r.numerator) ** 3 != r.numerator or icbrt(r.denominator) ** 3 != r.denominator:
            return False
    return True


def lift(offs, height):
    import cypari2
    from fractions import Fraction
    pari = cypari2.Pari()
    pari.allocatemem(1 << 30)
    h = [offs[0], offs[1], offs[2]]
    v = [offs[0], offs[3], offs[6]]
    rects = []
    for k0, k1 in ((0, 1), (1, 2), (0, 2)):
        for l0, l1 in ((0, 1), (1, 2), (0, 2)):
            rects.append((v[k1] - v[k0], h[l1] - h[l0], v[k0] + h[l0]))
    out = []
    z = pari("z")
    for vv, hh, o in rects:
        g = math.gcd(vv, hh)
        m, n = vv // g, hh // g
        s_ = Fraction(m, n)
        f = (z ** 2 - m * m) ** 3 + n * n * (3 * z ** 2 + m * m) ** 2
        pts = pari.hyperellratpoints(f, height)
        rec = {"m/n": f"{m}/{n}", "offset": o, "points": len(pts), "positive_X": 0, "rectangles": 0, "taus": []}
        for P in pts:
            if len(P) < 2:
                continue
            zv = Fraction(str(P[0]))
            yv = Fraction(str(P[1]))
            X = zv * zv - m * m
            if X <= 0:
                continue
            rec["positive_X"] += 1
            disc = 16 * m * m * (X + m * m)
            sq = Fraction(math.isqrt(disc.numerator), math.isqrt(disc.denominator))
            for r in ((2 * X + 4 * m * m + sq) / (2 * X), (2 * X + 4 * m * m - sq) / (2 * X)):
                if r == 1 or r == 0:
                    continue
                for Y in (yv, -yv):
                    w = Y * (r - 1) ** 3 / (4 * n * m * m)
                    if r ** 3 == 1:
                        continue
                    t = (w - (2 * s_ + 1) * r ** 3 + 1) / (2 * (r ** 3 - 1))
                    if r ** 3 * (t + s_) * (t + s_ + 1) != t * (t + 1):
                        continue
                    if t * (t + 1) * (t + s_) * (t + s_ + 1) == 0:
                        continue
                    if same_cube_class([t, t + 1, t + s_, t + s_ + 1]):
                        rec["rectangles"] += 1
                        tau = hh * t - o
                        ok = same_cube_class([tau + oo for oo in offs]) if all(tau + oo != 0 for oo in offs) else False
                        rec["taus"].append({"t": str(t), "tau": str(tau), "nine_cubes": ok})
                        if ok:
                            print(json.dumps({"ALERT": "common translate from a rectangle", "grid": offs,
                                              "tau": str(tau)}), file=sys.stderr, flush=True)
        out.append(rec)
        print(json.dumps(rec), flush=True)
    return out


def describe(offs, p, q):
    vals = [p + o * q for o in offs]               # q (tau + o)
    pos = all(v > 0 for v in vals) or all(v < 0 for v in vals)
    distinct = len(set(vals)) == 9
    zero = any(v == 0 for v in vals)
    return {"tau": f"{p}/{q}", "values": vals[:3], "positive_class": pos, "distinct": distinct, "has_zero": zero}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--grid", required=True, help="nine offsets, row major, o_00 first")
    ap.add_argument("--q-max", type=int, default=300)
    ap.add_argument("--p-max", type=int, default=30000)
    ap.add_argument("--control", action="store_true")
    ap.add_argument("--lift", action="store_true")
    ap.add_argument("--height", type=int, default=10000)
    args = ap.parse_args()
    offs = [int(x) for x in args.grid.split(",")]
    assert len(offs) == 9
    if args.control:
        # offsets of an additive cube grid shifted by -c: (x_kl^3 - c); tau = c must survive
        xs = [[1, 2, 3], [4, 5, 6], [7, 8, 9]]
        tested, surv = search([x ** 3 - 1 for row in xs for x in row], 2, 5)
        assert (1, 1) in surv, surv
        print(json.dumps({"control": "ok", "survivors": surv}))
        return
    if args.lift:
        lift(offs, args.height)
        return
    t0 = time.time()
    tested, surv = search(offs, args.q_max, args.p_max)
    hits = [describe(offs, p, q) for p, q in surv]
    for h in hits:
        if h["positive_class"] and h["distinct"] and not h["has_zero"]:
            print(json.dumps({"ALERT": "common translate: nine cubes", "grid": offs, **h}), file=sys.stderr, flush=True)
    print(json.dumps({"grid": offs, "q_max": args.q_max, "p_max": args.p_max, "tested": tested,
                      "survivors": len(surv), "hits": hits[:50], "seconds": round(time.time() - t0, 1)}), flush=True)


if __name__ == "__main__":
    main()
