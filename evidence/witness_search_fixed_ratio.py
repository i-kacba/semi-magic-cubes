#!/usr/bin/env python3
"""Third columns from the fixed-ratio cubic K_r of a 3 x 2 grid (WitnessFixedRatio.lean, report §11).

Two positive columns P0, P1 that share both gaps (D1, D2) are points of the diagonal cubic
K_r: (D2 - D1) X^3 - D2 Y1^3 + D1 Y2^3 = 0 with the rational point O = (1 : 1 : 1).  A rational point
P = (X : Y1 : Y2) of K_r is a third column exactly when (Y1^3 - X^3) D1^2 is a rational cube
(then P / kappa, kappa^3 = (Y1^3 - X^3)/D1, has gaps (D1, D2)).

Modes:
  --signs    on positive 3 x 2 grids, how often the low-degree points (partner O*P0, gap point O*O,
             chord P0*P1, tangential P0*P0) can be made positive (partner, O*O, tangential: never,
             proved in Lean; chord: observed).
  --search   finite exploratory search: for every 3 x 2 grid of the chosen sources, every point
             m P0 + n P1 + k (O*O) with |m|, |n| <= --box, |k| <= 1 (group law with origin O), the exact
             cube test, and for hits the full grid with positivity and distinctness (ALERT on a witness).
             Sources: the integer seeds of seeds-20000.txt (two triples per gap pair, rebuilt by the
             divisor method of complete.py), Euler rectangles with roots <= --max-root extended by
             new rows n0 M0 + n1 M1, |n0|, |n1| <= --rows, and (--corner) the positive rational grids
             of the corner family: columns 0, 1 and rows 0, 1 of the corner grid at rational t.
  --genus    over the ellipse fibers of witness_search_triple_contact_sieve.py, the branch count of the
             cube condition for each point m P0 + n P1 + k (O*O) of K_r over Q(t), and whether the same
             combination is positive at sample points of the fiber (genus = branch count - 2).

Run:  /tmp/wss-venv/bin/python -B witness_search_fixed_ratio.py --search --seeds seeds-20000.txt --box 3
"""

import argparse
import itertools
import json
import math
import sys
import time
from fractions import Fraction

import witness_search_parametric as wp

pari = wp.pari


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


def prim(p):
    g = math.gcd(*p)
    q = [x // g for x in p]
    if next(x for x in q if x) < 0:
        q = [-x for x in q]
    return tuple(q)


class KR:
    """Chord-tangent law on alpha X^3 + beta Y1^3 + gamma Y2^3 = 0 with origin O = (1 : 1 : 1)."""

    def __init__(self, D1, D2):
        self.c = (D2 - D1, -D2, D1)
        self.O = (1, 1, 1)
        self.OO = self.third(self.O, self.O)

    def on(self, p):
        return sum(c * x ** 3 for c, x in zip(self.c, p)) == 0

    def third(self, R, S):
        a = self.c
        if R == S:                                   # tangential point (diag_tangent)
            x, y, z = R
            T = (x * (a[1] * y ** 3 - a[2] * z ** 3), y * (a[2] * z ** 3 - a[0] * x ** 3),
                 z * (a[0] * x ** 3 - a[1] * y ** 3))
        else:                                        # chord third point (diag_chord)
            d1 = sum(a[i] * R[i] ** 2 * S[i] for i in range(3))
            d2 = sum(a[i] * S[i] ** 2 * R[i] for i in range(3))
            T = tuple(d2 * R[i] - d1 * S[i] for i in range(3))
        return prim(T) if any(T) else None

    def add(self, R, S):
        t = self.third(R, S)
        return None if t is None else self.third(self.O, t)

    def neg(self, R):
        return self.third(self.OO, R)

    def mul(self, P, n):
        if n < 0:
            P, n = self.neg(P), -n
        acc = self.O
        for _ in range(n):
            acc = self.add(acc, P) if acc is not None else None
        return acc


def positive_after_scaling(P, D1):
    """Sign test: P / kappa with kappa = real cube root of (Y1^3 - X^3)/D1 has all entries > 0."""
    g = P[1] ** 3 - P[0] ** 3
    if g == 0:
        return False
    s = 1 if g * D1 > 0 else -1
    return all(x * s > 0 for x in P)


def third_column(P, D1):
    """If (Y1^3 - X^3) D1^2 is a rational cube return P / kappa (exact), else None."""
    g = P[1] ** 3 - P[0] ** 3
    v = g * D1 * D1
    r = icbrt(v)
    if g == 0 or r ** 3 != v:
        return None
    kappa = Fraction(r, D1)                          # kappa^3 = g / D1
    return tuple(Fraction(x) / kappa for x in P)


def check_grid(c0, c1, c2):
    cols = [c0, c1, c2]
    grid = [[cols[j][i] for j in range(3)] for i in range(3)]
    additive = all(grid[i][j] ** 3 - grid[0][j] ** 3 == grid[i][0] ** 3 - grid[0][0] ** 3
                   for i in range(3) for j in range(3))
    cubes = [x ** 3 for row in grid for x in row]
    return {"grid": [[str(x) for x in row] for row in grid], "additive": additive,
            "distinct": len(set(cubes)) == 9, "positive": all(x > 0 for row in grid for x in row)}


# ---- sources of positive 3 x 2 grids ---------------------------------------------------------------

def starts(p, limit=None):
    """All x >= 1 with x^3 + p a positive cube, by y - x = delta | p (complete.py)."""
    out = []
    f = pari.factor(p)
    divs = [int(d) for d in pari.divisors(f)]
    for d in divs:
        if d ** 3 >= p:
            continue
        num = 4 * (p // d) - d * d
        if num <= 0 or num % 3:
            continue
        sq = num // 3
        r = math.isqrt(sq)
        if r * r != sq or (r - d) % 2:
            continue
        x = (r - d) // 2
        if x >= 1:
            out.append(x)
    return sorted(set(out))


def seed_grids(path):
    for line in open(path):
        p, q = map(int, line.split())
        xs = [x for x in starts(p) if icbrt(x ** 3 + q) ** 3 == x ** 3 + q]
        cols = [(x, icbrt(x ** 3 + p), icbrt(x ** 3 + q)) for x in xs]
        for c0, c1 in itertools.combinations(cols, 2):
            yield {"source": f"seed {p} {q}"}, c0, c1


def rectangles(max_root):
    sums = {}
    for c in range(1, max_root + 1):
        for d in range(c, max_root + 1):
            sums.setdefault(c ** 3 + d ** 3, []).append((c, d))
    for s, pairs in sums.items():
        for (a, b), (c, d) in itertools.combinations(pairs, 2):
            yield a, b, c, d


def euler_grids(max_root, rows):
    for a, b, c, d in rectangles(max_root):
        D = pari(c) ** 3 - pari(a) ** 3
        M0, M1 = wp.to_w(D, pari(a), pari(c)), wp.to_w(D, pari(d), pari(b))
        for n0, n1 in itertools.product(range(-rows, rows + 1), repeat=2):
            if (n0, n1) in ((0, 0), (1, 0), (0, 1)):
                continue
            P = wp.add(wp.mul(M0, n0), wp.mul(M1, n1))
            if P is None or P[0] == 0:
                continue
            u, u2 = wp.from_w(D, P)
            q = lambda x: Fraction(int(pari.numerator(x)), int(pari.denominator(x)))
            c0, c1 = (Fraction(a), Fraction(d), q(u)), (Fraction(c), Fraction(b), q(u2))
            if not all(v > 0 for v in c0 + c1):
                continue
            den = math.lcm(*[v.denominator for v in c0 + c1])
            yield ({"source": f"rect {a},{b},{c},{d} row {n0},{n1}"},
                   tuple(int(v * den) for v in c0), tuple(int(v * den) for v in c1))


def corner_grids(mu_height, t_height):
    """Positive 3 x 2 grids from the corner family: at every rational t of height <= t_height on the
    ellipse fibers (mu = x^2 + 3y^2 of height <= mu_height, four sign choices) with all eight cells
    positive, the columns (a, d, u), (c, b, u2) and, transposed, the rows (a, c, s), (d, b, s2)."""
    import witness_search_triple_contact_sieve as ts
    for mu in ts.mus(mu_height):
        for row, col in ts.SIGNS:
            fib = ts.fiber(mu, row, col)
            if fib is None:
                continue
            for n in range(1, t_height + 1):
                for m in range(-t_height, t_height + 1):
                    if math.gcd(m, n) != 1:
                        continue
                    tv = pari(m) / n
                    vals = [Fraction(int(pari.numerator(v)), int(pari.denominator(v)))
                            for v in (pari.subst(f, "t", tv) for f in fib["cells"])]
                    a, c, s, d, b, s2, u, u2 = vals
                    if not all(v > 0 for v in vals) or len(set(vals)) < 8:
                        continue
                    for tag, c0, c1 in (("cols", (a, d, u), (c, b, u2)), ("rows", (a, c, s), (d, b, s2))):
                        den = math.lcm(*[v.denominator for v in c0 + c1])
                        yield ({"source": f"corner mu={mu} signs={row},{col} t={m}/{n} {tag}"},
                               tuple(int(v * den) for v in c0), tuple(int(v * den) for v in c1))


# ---- modes -------------------------------------------------------------------------------------------

def run_search(grids, box):
    stats = {"grids": 0, "points": 0, "positive_points": 0, "cube_hits": 0, "seconds": 0.0}
    hits = []
    t0 = time.time()
    for meta, c0, c1 in grids:
        D1, D2 = c0[1] ** 3 - c0[0] ** 3, c0[2] ** 3 - c0[0] ** 3
        if D1 == 0 or D2 == 0 or D1 == D2:
            continue
        K = KR(D1, D2)
        p0, p1 = prim(c0), prim(c1)
        assert K.on(p0) and K.on(p1)
        stats["grids"] += 1
        m0 = {m: K.mul(p0, m) for m in range(-box, box + 1)}
        m1 = {n: K.mul(p1, n) for n in range(-box, box + 1)}
        mk = {k: K.mul(K.OO, k) for k in (-1, 0, 1)}
        seen = set()
        for m, n, k in itertools.product(range(-box, box + 1), range(-box, box + 1), (-1, 0, 1)):
            if None in (m0[m], m1[n], mk[k]):
                continue
            P = K.add(K.add(m0[m], m1[n]), mk[k])
            if P is None or P in seen or P in (K.O, p0, p1):
                continue
            seen.add(P)
            stats["points"] += 1
            pos = positive_after_scaling(P, D1)
            stats["positive_points"] += pos
            col = third_column(P, D1)
            if col is None:
                continue
            stats["cube_hits"] += 1
            g = check_grid(tuple(map(Fraction, c0)), tuple(map(Fraction, c1)), col)
            rec = {**meta, "combo": [m, n, k], "point": [str(x) for x in P], **g}
            hits.append(rec)
            if g["additive"] and g["distinct"] and g["positive"]:
                print(json.dumps({"ALERT": "nine-cube witness", **rec}), file=sys.stderr, flush=True)
    stats["seconds"] = round(time.time() - t0, 1)
    return stats, hits


def run_signs(grids):
    st = {"grids": 0, "partner_pos": 0, "gap_point_pos": 0, "chord_pos": 0, "tangential_pos": 0}
    for meta, c0, c1 in grids:
        D1, D2 = c0[1] ** 3 - c0[0] ** 3, c0[2] ** 3 - c0[0] ** 3
        if D1 == 0 or D2 == 0 or D1 == D2:
            continue
        K = KR(D1, D2)
        p0, p1 = prim(c0), prim(c1)
        st["grids"] += 1
        for key, P in (("partner_pos", K.third(K.O, p0)), ("gap_point_pos", K.OO),
                       ("chord_pos", K.third(p0, p1)), ("tangential_pos", K.third(p0, p0))):
            if P is not None and positive_after_scaling(P, D1):
                st[key] += 1
    return st


def run_genus(mus, box):
    import witness_search_triple_contact as tc

    def primpol(p):
        p = [pari.simplify(x) for x in p]
        den = pari(1)
        for x in p:
            den = pari.lcm(den, pari.denominator(x))
        q = [pari.simplify(x * den) for x in p]
        g = pari(0)
        for x in q:
            g = pari.gcd(g, x)
        return tuple(pari.simplify(x / g) for x in q)

    class KRpol(KR):
        def __init__(self, D1, D2):
            self.c = (D2 - D1, -D2, D1)
            self.O = (pari(1), pari(1), pari(1))
            self.OO = self.third(self.O, self.O)

        def third(self, R, S):
            a = self.c
            same = all(pari.simplify(R[i] * S[j] - R[j] * S[i]) == 0 for i in range(3) for j in range(i + 1, 3))
            if same:
                x, y, z = R
                T = (x * (a[1] * y ** 3 - a[2] * z ** 3), y * (a[2] * z ** 3 - a[0] * x ** 3),
                     z * (a[0] * x ** 3 - a[1] * y ** 3))
            else:
                d1 = sum(a[i] * R[i] ** 2 * S[i] for i in range(3))
                d2 = sum(a[i] * S[i] ** 2 * R[i] for i in range(3))
                T = tuple(d2 * R[i] - d1 * S[i] for i in range(3))
            return primpol(T)

    def branch(v):
        num, den = pari.numerator(v), pari.denominator(v)
        B = 0
        for part in (num, den):
            if pari.poldegree(part, "t") > 0:
                f = pari.factor(part)
                B += sum(int(pari.poldegree(h, "t")) for h, k in zip(f[0], f[1]) if int(k) % 3)
        return B + (1 if (int(pari.poldegree(den, "t")) - int(pari.poldegree(num, "t"))) % 3 else 0)

    out = []
    for mu in mus:
        for n0, n1 in ((1, -1), (1, 1)):
            a, b, c, d = tc.conic_family("C", pari(mu))
            D = c ** 3 - a ** 3
            M0, M1 = wp.to_w(D, a, c), wp.to_w(D, d, b)
            u, u2 = wp.from_w(D, wp.add(wp.mul(M0, n0), wp.mul(M1, n1)))
            c0, c1 = (a, d, u), (c, b, u2)
            D1, D2 = pari.simplify(d ** 3 - a ** 3), pari.simplify(u ** 3 - a ** 3)
            K = KRpol(D1, D2)
            p0, p1 = primpol(c0), primpol(c1)
            # positivity flags: the same combination on the integer grids at sample points t where
            # both columns are positive (exact law of KR)
            samples = []
            for tv in (Fraction(1), Fraction(2), Fraction(3), Fraction(1, 2), Fraction(-1, 3), Fraction(5, 4),
                       Fraction(-2), Fraction(7, 3), Fraction(-3, 5), Fraction(4)):
                ev = [Fraction(int(pari.numerator(x)), int(pari.denominator(x)))
                      for x in (pari.subst(f, "t", pari(tv.numerator) / tv.denominator) for f in c0 + c1)]
                if all(v > 0 for v in ev) and len(set(ev)) == 6:
                    den = math.lcm(*[v.denominator for v in ev])
                    q0, q1 = tuple(int(v * den) for v in ev[:3]), tuple(int(v * den) for v in ev[3:])
                    d1i, d2i = q0[1] ** 3 - q0[0] ** 3, q0[2] ** 3 - q0[0] ** 3
                    if d1i and d2i and d1i != d2i:
                        samples.append((KR(d1i, d2i), prim(q0), prim(q1), d1i))
            table = []
            for m, n, k in itertools.product(range(-box, box + 1), range(-box, box + 1), (-1, 0, 1)):
                if (m, n, k) in ((0, 0, 0), (1, 0, 0), (0, 1, 0)):
                    continue
                P = K.add(K.add(K.mul(p0, m), K.mul(p1, n)), K.mul(K.OO, k))
                g = pari.simplify(P[1] ** 3 - P[0] ** 3)
                if g == 0:
                    continue
                pos = 0
                for Ki, q0, q1, d1i in samples:
                    Pi = Ki.add(Ki.add(Ki.mul(q0, m), Ki.mul(q1, n)), Ki.mul(Ki.OO, k))
                    pos += bool(Pi is not None and positive_after_scaling(Pi, d1i))
                table.append({"combo": [m, n, k], "branch_points": branch(pari.simplify(g * D1 ** 2)),
                              "positive_at_samples": f"{pos}/{len(samples)}"})
            table.sort(key=lambda r: r["branch_points"])
            capable = [r for r in table if not r["positive_at_samples"].startswith("0/")]
            rec = {"mu": mu, "row": [n0, n1], "lowest": table[:6], "lowest_positive_capable": capable[:4]}
            out.append(rec)
            print(json.dumps(rec), flush=True)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--signs", action="store_true")
    ap.add_argument("--genus", action="store_true")
    ap.add_argument("--seeds", help="integer gap-pair seeds (two triples per line pair)")
    ap.add_argument("--max-root", type=int, default=0, help="Euler rectangles with roots <= this")
    ap.add_argument("--corner", nargs=2, type=int, metavar=("MU_HEIGHT", "T_HEIGHT"),
                    help="positive 3 x 2 and 2 x 3 grids of the corner family")
    ap.add_argument("--rows", type=int, default=2)
    ap.add_argument("--box", type=int, default=3)
    ap.add_argument("--mu", nargs="*", default=["3/4", "4/3", "7/9", "3"])
    args = ap.parse_args()

    def grids():
        if args.seeds:
            yield from seed_grids(args.seeds)
        if args.max_root:
            yield from euler_grids(args.max_root, args.rows)
        if args.corner:
            yield from corner_grids(*args.corner)

    if args.signs:
        print(json.dumps({"mode": "signs", **run_signs(grids())}), flush=True)
    if args.search:
        stats, hits = run_search(grids(), args.box)
        print(json.dumps({"mode": "search", "box": args.box, **stats, "hits": hits[:100]}), flush=True)
    if args.genus:
        run_genus(args.mu, 2)


if __name__ == "__main__":
    main()
