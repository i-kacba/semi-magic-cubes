"""Checks for global_height_bound.md.

Run from this directory (PARI through cypari2, as for h2_rank_run.py):

    python3 -m venv /tmp/h2venv && /tmp/h2venv/bin/pip install cypari2
    /tmp/h2venv/bin/python -B global_height_checks.py > global_height_checks.log

1. The identity behind the spread inequality, and 6 | m on every rectangle
   a^3 + d^3 = b^3 + c^3 with roots below 1500 (gcd of all m is exactly 6).
2. Row points of the 1,477 primitive two-row configurations in seeds-20000.txt
   on Y^2 = X^3 + 16(pq(q-p))^2: canonical heights against the Voutier-Yabuta
   lower bound, height of the difference, the Gram angle of the two rows, and
   the common radius rho of Proposition 3.1 (y^2 < p, z^2 < q, hhat < rho).
3. The first 25 primitive gaps with three positive pairs (roots below 3000) on
   Y^2 = X^3 - 432 H^2: heights against the same bound, and exact chord
   relations P_i = +-P_j +- P_k.

Heights use Silverman's normalisation hhat = lim h(x(2^n P)) / (2 4^n), which
is half of PARI's ellheight.  They are floating-point values, not certified
intervals.
"""

from collections import defaultdict
from fractions import Fraction
from math import acos, degrees, gcd, isqrt, log, sqrt
from itertools import product

import cypari2

pari = cypari2.Pari()
pari.allocatemem(10**9)


def icbrt(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def cube_pairs(gap):
    """All (x, y) with 0 < x < y and y^3 - x^3 = gap."""
    for d in range(1, icbrt(gap - 1) + 1):
        quotient, r = divmod(gap, d)
        if r:
            continue
        square, r = divmod(4 * quotient - d * d, 3)
        if r:
            continue
        t = isqrt(square)
        if t * t != square:
            continue
        x, r = divmod(t - d, 2)
        if r or x <= 0:
            continue
        yield x, x + d


def sixth_power_free(b):
    sign = -1 if b < 0 else 1
    f = pari.factor(abs(b))
    out = 1
    for i in range(len(f[0])):
        out *= int(f[0][i]) ** (int(f[1][i]) % 6)
    return sign * out


def vy_lower_bound(b):
    """Voutier-Yabuta, Acta Arith. 173 (2016), Thm 1.2, for y^2 = x^3 + b, b sixth-power-free."""
    E = pari.ellinit([0, 0, 0, 0, b])
    tamagawa = set()
    f = pari.factor(abs(b))
    for i in range(len(f[0])):
        prime = int(f[0][i])
        if prime > 3:
            tamagawa.add(int(pari.elllocalred(E, prime)[3]))
    lb, l2, l3 = log(abs(b)), log(2), log(3)
    if tamagawa <= {1}:
        return "a", lb / 6 - (l2 + l3 / 2 if b < 0 else 2 * l2 / 3 + 3 * l3 / 4 + 0.006)
    if tamagawa <= {1, 2, 4}:
        return "b", lb / 24 - (l2 / 4 + 5 * l3 / 48 if b < 0 else l2 / 6 + l3 / 6 + 0.002)
    if tamagawa <= {1, 3}:
        return "c", lb / 18 - (2 * l2 / 9 + l3 / 4 + 0.004 if b < 0 else l2 / 3 + l3 / 6 + 0.004)
    return "d", lb / 36 - (0.2247 if b < 0 else 0.2262)


def hhat(E, P):
    return float(pari.ellheight(E, P)) / 2


def check_identities():
    for a, h, v in product(range(1, 7), repeat=3):
        s = a + h + v
        d3 = (a + h)**3 + (a + v)**3 - a**3
        assert s**3 - d3 == 3 * h * v * (2 * a + h + v)
    sums = defaultdict(list)
    limit = 1500
    for x in range(1, limit):
        for y in range(x, limit):
            sums[x**3 + y**3].append((x, y))
    g, count, least = 0, 0, None
    for reps in sums.values():
        for a, d in reps:
            for b, c in reps:
                if a < b <= c < d:
                    m = b + c - a - d
                    h, v = b - a, c - a
                    assert m > 0 and m % 6 == 0
                    assert m * (a + max(h, v)) < 2 * h * v      # m < 2hv/(a+M)
                    assert 3 * (a + max(h, v)) < h * v          # with m >= 6
                    g = gcd(g, m)
                    count += 1
                    least = m if least is None else min(least, m)
    print(f"[1] identity s^3-d^3 = 3hv(2a+h+v) checked; {count} rectangles with roots < {limit}: "
          f"every m > 0, gcd(m) = {g}, least m = {least}, m(a+M) < 2hv and 3(a+M) < hv hold")


def check_two_rows(path):
    seen = set()
    row_ratio, diff_ratio, angles, rho_ratio, cases = [], [], [], [], defaultdict(int)
    with open(path) as fh:
        for line in fh:
            p, q = map(int, line.split())
            rows = []
            for x, y in cube_pairs(p):
                z = icbrt(x**3 + q)
                if z**3 == x**3 + q:
                    rows.append((x, y, z))
            assert len(rows) == 2
            g = 0
            for r in rows:
                for t in r:
                    g = gcd(g, t)
            key = tuple(tuple(t // g for t in r) for r in rows)
            if key in seen:
                continue
            seen.add(key)
            b = 16 * (p * q * (q - p))**2
            E = pari.ellinit([0, 0, 0, 0, b])
            pts = []
            for x, y, z in rows:
                X = Fraction(4 * p * q * y * z, x * x)
                Y = 4 * p * q * (Fraction(2 * p * q, x**3) + p + q)
                P = pari(f"[{X.numerator}/{X.denominator}, {Y.numerator}/{Y.denominator}]")
                assert pari.ellisoncurve(E, P)
                pts.append(P)
            case, bound = vy_lower_bound(sixth_power_free(b))
            cases[case] += 1
            # Proposition 3.1: common radius for positive integral rows.
            rho = log(2) + 0.75 * log(p * q) + log(4 * p * q * (q - p)) / 3 + 0.3
            for x, y, z in rows:
                assert y * y < p and z * z < q
            h0, h1 = hhat(E, pts[0]), hhat(E, pts[1])
            assert max(h0, h1) < rho
            rho_ratio.append(max(h0, h1) / rho)
            hd = hhat(E, pari.ellsub(E, pts[0], pts[1]))
            pairing = (h0 + h1 - hd) / 2
            angles.append(degrees(acos(abs(pairing) / sqrt(h0 * h1))))
            row_ratio += [h0 / bound, h1 / bound]
            diff_ratio.append(hd / bound)
    print(f"[2] two-row configurations: {len(seen)} primitive, Voutier-Yabuta cases {dict(cases)}")
    print(f"    rows hhat / VY bound in [{min(row_ratio):.3f}, {max(row_ratio):.3f}]")
    print(f"    hhat(R0 - R1) / VY bound in [{min(diff_ratio):.3f}, {max(diff_ratio):.3f}]")
    print(f"    angle between the two rows in the height pairing >= {min(angles):.2f} degrees")
    print(f"    every row has y^2 < p, z^2 < q and hhat < rho; max hhat/rho = {max(rho_ratio):.3f}")


def check_single_gap(limit, wanted):
    reps = defaultdict(list)
    for x in range(1, limit):
        for y in range(x + 1, limit):
            reps[y**3 - x**3].append((x, y))
    row_ratio, chord, done, cases = [], 0, 0, defaultdict(int)
    for H in sorted(reps):
        lst = reps[H]
        if len(lst) < 3:
            continue
        g = 0
        for x, y in lst:
            g = gcd(gcd(g, x), y)
        if g != 1:
            continue
        lst = lst[:3]
        b = -432 * H * H
        E = pari.ellinit([0, 0, 0, 0, b])
        pts = [pari(f"[{12 * H}/{y - x}, {36 * H * (x + y)}/{y - x}]") for x, y in lst]
        assert all(pari.ellisoncurve(E, P) for P in pts)
        case, bound = vy_lower_bound(sixth_power_free(b))
        cases[case] += 1
        row_ratio += [hhat(E, P) / bound for P in pts]
        relation = False
        for i, j, k in ((0, 1, 2), (1, 0, 2), (2, 0, 1)):
            for sj, sk in product((1, -1), repeat=2):
                Pj = pts[j] if sj == 1 else pari.ellneg(E, pts[j])
                Pk = pts[k] if sk == 1 else pari.ellneg(E, pts[k])
                S = pari.elladd(E, Pj, Pk)
                if S == pts[i] or S == pari.ellneg(E, pts[i]):
                    relation = True
        chord += relation
        done += 1
        if done == wanted:
            break
    print(f"[3] single gaps with three primitive positive pairs: {done} gaps, "
          f"Voutier-Yabuta cases {dict(cases)}")
    print(f"    rows hhat / VY bound in [{min(row_ratio):.3f}, {max(row_ratio):.3f}]")
    print(f"    exact relation P_i = +-P_j +- P_k holds for {chord} of {done} gaps")


if __name__ == "__main__":
    check_identities()
    check_two_rows("seeds-20000.txt")
    check_single_gap(3000, 25)
