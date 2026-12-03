#!/usr/bin/env python3
"""Genus of the ninth-cell cover over rational curves of cube rectangles.

Euler's parametrization a^3 + b^3 = c^3 + d^3 (p, q free) restricted to a line in the (p, q)
plane gives a rational curve of rectangles  [[a, c], [d, b]]  over Q(t).  The column-pair curve
E_D (D = c^3 - a^3) carries the sections M0 = (a, c), M1 = (d, b); the row-pair curve E_H
(H = d^3 - a^3) carries M0' = (a, d), M1' = (c, b).  A new row  n0 M0 + n1 M1  and a new column
m0 M0' + m1 M1'  give a rational curve of eight-cube grids, and its nine-cube lift is the curve
y^3 = N(t),  N = u^3 + s^3 - a^3.  That cyclic triple cover of the t-line is branched exactly
at the points where ord N is not divisible by 3, so its genus is B - 2 for B branch points.
Genus 0 or 1 would be a rational or elliptic curve of nine-cube grids (infinitely many grids
if it has a nonsingular positive point and, for genus 1, positive rank).  The script reports
the branch counts; no curve with B <= 4 has turned up.

Run:  /tmp/wss-venv/bin/python -B witness_search_parametric.py --coeff 2
"""

import argparse
import itertools
import json

import cypari2

pari = cypari2.Pari()
pari.allocatemem(1 << 31)
T = pari("t")


def euler(p, q):
    s = p**2 + 3 * q**2
    return 1 - (p - 3 * q) * s, -1 + (p + 3 * q) * s, (p + 3 * q) - s**2, -(p - 3 * q) + s**2


def to_w(D, x, y):
    return 12 * D / (y - x), -36 * D * (x + y) / (y - x)


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == -y2:
            return None
        lam = 3 * x1**2 / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam**2 - x1 - x2
    return x3, lam * (x1 - x3) - y1


def mul(P, n):
    if n < 0:
        P = (P[0], -P[1])
        n = -n
    R = None
    while n:
        if n & 1:
            R = add(R, P)
        P = add(P, P) if n > 1 else P
        n >>= 1
    return R


def from_w(D, P):
    A, B = P
    return (-B - 36 * D) / (6 * A), (36 * D - B) / (6 * A)


def sqfree_profile(f):
    """Yun: [(multiplicity, degree)] of the squarefree decomposition of a polynomial in t."""
    f = pari.Pol(f, "t")
    out = []
    if pari.poldegree(f, "t") <= 0:
        return out
    df = pari.deriv(f, "t")
    b = pari.gcd(f, df)
    c = f / b
    d = df / b - pari.deriv(c, "t")
    i = 1
    while pari.poldegree(c, "t") > 0:
        a = pari.gcd(c, d)
        if pari.poldegree(a, "t") > 0:
            out.append((i, int(pari.poldegree(a, "t"))))
        c = c / a
        d = d / a - pari.deriv(c, "t")
        i += 1
    return out


def branch_points(N):
    num, den = pari.numerator(N), pari.denominator(N)
    B = 0
    for part in (num, den):
        B += sum(deg for mult, deg in sqfree_profile(part) if mult % 3)
    inf = int(pari.poldegree(den, "t")) - int(pari.poldegree(num, "t"))
    if inf % 3:
        B += 1
    return B, int(pari.poldegree(num, "t")), int(pari.poldegree(den, "t"))


def family(p, q, coeff):
    a, b, c, d = euler(p, q)
    x1 = a
    D, H = c**3 - a**3, d**3 - a**3
    M0, M1 = to_w(D, a, c), to_w(D, d, b)
    N0, N1 = to_w(H, a, d), to_w(H, c, b)
    combos = [v for v in itertools.product(range(-coeff, coeff + 1), repeat=2)
              if v not in ((0, 0), (1, 0), (0, 1))]
    rows = {}
    cols = {}
    for n0, n1 in combos:
        P = add(mul(M0, n0), mul(M1, n1))
        if P is not None and P[0] != 0:
            rows[(n0, n1)] = from_w(D, P)
        Q = add(mul(N0, n0), mul(N1, n1))
        if Q is not None and Q[0] != 0:
            cols[(n0, n1)] = from_w(H, Q)
    results = []
    samples = [pari(f"{k}/8") for k in range(-80, 81)]
    for (kr, (u, u2)), (kc, (s, s2)) in itertools.product(rows.items(), cols.items()):
        N = u**3 + s**3 - x1**3
        if N == 0:
            continue
        # A curve whose grids repeat a cube identically (e.g. 2 M1' = M0' on lines through the
        # origin, where s = x1) is degenerate: it never gives nine distinct cubes.
        cubes = [f**3 for f in (a, c, d, b, u, u2, s, s2)] + [N]
        if any(cubes[i] == cubes[j] for i in range(9) for j in range(i)):
            degenerate_count[0] += 1
            continue
        B, dn, dd = branch_points(N)
        if B == 0:
            print(json.dumps({"ALERT": "nondegenerate curve with N = const * cube",
                              "p": str(p), "q": str(q), "row": kr, "col": kc, "N": str(N)}),
                  flush=True)
        positive = None
        if B <= args_low:
            # Is there a sample t with all eight roots and N positive (a positive real branch)?
            positive = False
            for v in samples:
                try:
                    vals = [pari.subst(f, "t", v) for f in (a, c, d, b, u, u2, s, s2, N)]
                except cypari2.PariError:
                    continue
                if all(x > 0 for x in vals):
                    positive = True
                    break
        results.append((B, kr, kc, dn, dd, positive))
    return results


args_low = 30
degenerate_count = [0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--coeff", type=int, default=1)
    ap.add_argument("--random", type=int, default=0, help="add this many random lines")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--quiet", action="store_true", help="print only the summary line")
    args = ap.parse_args()
    t = T
    lines = [("p=t,q=1", t, 1), ("p=t,q=2", t, 2), ("p=t,q=1/2", t, pari("1/2")),
             ("p=1,q=t", 1, t), ("p=2,q=t", 2, t), ("p=t,q=t+1", t, t + 1),
             ("p=t,q=2t-1", t, 2 * t - 1), ("p=t,q=1/3", t, pari("1/3"))]
    import random
    rng = random.Random(args.seed)
    seen = set()
    while len(seen) < args.random:
        al, be, ga, de = (rng.randint(-4, 4) for _ in range(4))
        dv = rng.choice([1, 2, 3])
        if (al, ga) == (0, 0) or (al, be, ga, de, dv) in seen:
            continue
        seen.add((al, be, ga, de, dv))
        lines.append((f"p=({al}t+{be})/{dv},q=({ga}t+{de})/{dv}",
                      (al * t + be) / pari(dv), (ga * t + de) / pari(dv)))
    overall = []
    for name, p, q in lines:
        res = family(p, q, args.coeff)
        if args.quiet:
            overall.extend((r[0], bool(r[5]), name, r[1], r[2]) for r in res)
            continue
        res.sort(key=lambda r: r[:5])
        hist = {}
        for r in res:
            hist[r[0]] = hist.get(r[0], 0) + 1
        pos = [r for r in res if r[5]]
        print(json.dumps({"line": name, "pairs": len(res), "min_branch": res[0][0] if res else None,
                          "best": [[r[0], list(r[1]), list(r[2]), r[3], r[4], r[5]] for r in res[:3]],
                          "min_branch_positive_sample": pos[0][0] if pos else None,
                          "best_positive": [[r[0], list(r[1]), list(r[2])] for r in pos[:3]],
                          "branch_hist_low": sorted(hist.items())[:8]}), flush=True)
        overall.extend((r[0], bool(r[5]), name, r[1], r[2]) for r in res)
    overall.sort()
    posall = [r for r in overall if r[1]]
    hist = {}
    for r in overall:
        hist[r[0]] = hist.get(r[0], 0) + 1
    print(json.dumps({"families": len(lines), "coeff": args.coeff, "pairs": len(overall),
                      "degenerate_pairs_skipped": degenerate_count[0],
                      "min_branch": overall[0][0], "min_genus": overall[0][0] - 2,
                      "at": [overall[0][2], overall[0][3], overall[0][4]],
                      "min_branch_with_positive_sample": posall[0][0] if posall else None,
                      "positive_at": [posall[0][2], posall[0][3], posall[0][4]] if posall else None,
                      "branch_hist_low": sorted(hist.items())[:10],
                      "probe_threshold_B": args_low}), flush=True)


if __name__ == "__main__":
    main()
