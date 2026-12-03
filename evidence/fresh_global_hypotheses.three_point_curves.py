"""Enumerate fixed three-point curves and sample families with free parameters.

A three-point curve is a curve in V whose image in the space of additive grids
is a rational curve meeting the nine boundary hyperplanes only over three
rational points of P^1.  After a Moebius change these are s=0, t=0, s+t=0, and
every cell is a monomial term

    N_c(s, t) = Y_c * s^a * t^b * (s+t)^g,      a + b + g = k  (same k for all c),

with N additive as a grid of binary forms.  The cube roots
x_c = (mu*Y_c*l1^a*l2^b*l3^g)^(1/3) * X1^a X2^b X3^g live on the plane cubic
l1*X1^3 + l2*X2^3 = l3*X3^3 (j = 0), so such a curve has genus <= 1.

Degree bound: for a grid through a point with nine distinct positive cubes no
rectangle relation has a vanishing proper subsum (that would force two equal
cells or two cells of opposite sign).  Brownawell-Masser for four S-units with
|S| = 3 on P^1 bounds the reduced degree of each rectangle by 3.  Any two
cells share a rectangle, so after removing the common monomial factor every
exponent lies in [0, 3] and k <= 6.  At k = 1 only the three monomial gap
directions are checked.  At k = 2..6, fixed configurations are checked exactly;
two specializations of a free family leave the other parameter values open.

Method (translated triples of forms).  Row differences P = N_1s - N_0s and
P' = N_2s - N_0s do not depend on the column s.  A 'start' of a form P is a
monomial term Q = Y*m with Q + P = Y'*m' a monomial term.  Every P with three
starts lies on three planes span(m, m'), so P is a monomial direction or lies on
the intersection line of two such planes; all candidates are enumerated, then
pairs (P, lambda*P'') sharing three starts with a common lambda.

Run: python3 -B fresh_global_hypotheses.three_point_curves.py [KMAX]
"""
import sys
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
FREE = "free"


def monomials(k):
    return [(a, b, k - a - b) for a in range(min(k, 3) + 1) for b in range(min(k - a, 3) + 1)
            if k - a - b <= 3]


def expand(e, k):
    a, b, g = e
    v = [0] * (k + 1)
    for j in range(g + 1):
        v[b + j] += comb(g, j)
    return v


def rref_nullspace(rows, n):
    m = [list(map(Fraction, r)) for r in rows]
    piv, rk = [], 0
    for c in range(n):
        p = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[rk], m[p] = m[p], m[rk]
        inv = 1 / m[rk][c]
        m[rk] = [x * inv for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[rk])]
        piv.append(c)
        rk += 1
    basis = []
    for f in range(n):
        if f in piv:
            continue
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -m[i][f]
        basis.append(v)
    return basis


def normalize(v):
    v = [Fraction(x) for x in v]
    den = 1
    for x in v:
        den = den * x.denominator // gcd(den, x.denominator)
    w = [int(x * den) for x in v]
    g = 0
    for x in w:
        g = gcd(g, abs(x))
    w = [x // g for x in w]
    lead = next(x for x in w if x != 0)
    if lead < 0:
        w = [-x for x in w]
    return tuple(w)


def candidates(k, mons, vec):
    """Normalized forms P that might have three starts."""
    cand = set(normalize(vec[e]) for e in mons)
    planes = [(e1, e2) for e1, e2 in combinations(mons, 2)]
    for (a, b), (c, d) in combinations(planes, 2):
        # x*va + y*vb = z*vc + w*vd  -> nullspace in (x,y,z,w)
        rows = [[vec[a][i], vec[b][i], -vec[c][i], -vec[d][i]] for i in range(k + 1)]
        ns = rref_nullspace(rows, 4)
        if len(ns) != 1:
            continue
        x, y = ns[0][0], ns[0][1]
        P = [x * vec[a][i] + y * vec[b][i] for i in range(k + 1)]
        if any(P):
            cand.add(normalize(P))
    return cand


def starts(P, k, mons, vec):
    """Starts (m, Y) of P: Y*m + P = Y'*m'.  Y = FREE for the same-monomial family."""
    out = []
    for m in mons:
        for m2 in mons:
            if m == m2:
                # (Y'-Y) m = P: P proportional to m, any Y
                ns = rref_nullspace([[vec[m][i], -P[i]] for i in range(k + 1)], 2)
                if len(ns) == 1 and ns[0][0] != 0 and ns[0][1] != 0:
                    c = ns[0][1] / ns[0][0]   # P = (1/c) m  -> step = 1/c
                    out.append((m, FREE, m2, 1 / c))
                continue
            # Y' m2 - Y m = P
            rows = [[vec[m2][i], -vec[m][i], -P[i]] for i in range(k + 1)]
            ns = rref_nullspace(rows, 3)
            if len(ns) != 1 or ns[0][2] == 0:
                continue
            yp, y = ns[0][0] / ns[0][2], ns[0][1] / ns[0][2]
            if y != 0 and yp != 0:
                out.append((m, y, m2, yp))
    return out


def search(k):
    mons = monomials(k)
    vec = {e: expand(e, k) for e in mons}
    cand = sorted(candidates(k, mons, vec))
    st = {}
    for P in cand:
        s = starts(P, k, mons, vec)
        if len(s) >= 3 or any(x[1] == FREE for x in s):
            st[P] = s
    grids = []
    families = []
    keys = list(st)
    for P in keys:
        for P2 in keys:
            # A column is a common start: (m, Y) of P and (m, Y/lam) of P2.
            # Column builders take (lam, Y) and return the three cells.
            cols = []   # (pinned lam or None, needs free Y, builder)
            for (m, y, m1, y1) in st[P]:
                for (n, z, n2, z2) in st[P2]:
                    if n != m:
                        continue
                    if y != FREE and z != FREE:
                        lam = y / z
                        cols.append((lam, False, lambda L, Y, m=m, y=y, m1=m1, y1=y1, n2=n2, z2=z2:
                                     ((m, y), (m1, y1), (n2, z2 * L))))
                    elif y == FREE and z != FREE:      # P = y1*m, start Y = lam*z
                        cols.append((None, False, lambda L, Y, m=m, z=z, y1=y1, n2=n2, z2=z2:
                                     ((m, L * z), (m, L * z + y1), (n2, L * z2))))
                    elif y != FREE and z == FREE:      # P2 = z2*m
                        cols.append((None, False, lambda L, Y, m=m, y=y, m1=m1, y1=y1, z2=z2:
                                     ((m, y), (m1, y1), (m, y + L * z2))))
                    else:                              # both proportional to m
                        cols.append((None, True, lambda L, Y, m=m, y1=y1, z2=z2:
                                     ((m, Y), (m, Y + y1), (m, Y + L * z2))))
            if len(cols) < 3:
                continue
            for trio in combinations(cols, 3):
                pins = {c[0] for c in trio if c[0] is not None}
                if len(pins) > 1:
                    continue
                free_params = (0 if pins else 1) + sum(1 for c in trio if c[1])
                entry = (k, P, P2, next(iter(pins)) if pins else None, trio, free_params)
                (grids if free_params == 0 else families).append(entry)
    return grids, families, len(cand), len(st)


RNG_VALUES = [Fraction(37, 11), Fraction(-53, 17), Fraction(101, 29), Fraction(7, 61)]


def grid_forms(k, P, P2, lam, trio, free_params=0, trial=0):
    L = lam if lam is not None else RNG_VALUES[trial % 4] + trial
    rows = [[], [], []]
    for idx, (_, _, build) in enumerate(trio):
        Y = RNG_VALUES[(trial + idx + 1) % 4] * (idx + 2)
        cells = build(L, Y)
        for r in range(3):
            rows[r].append(cells[r])
    return rows


def classify(rows, k):
    """'ok', 'repeat', 'opposite', 'nonadditive', 'zero' or 'unnormalized'."""
    cells = [(r, s) for r in range(3) for s in range(3)]
    forms = {}
    for r, s in cells:
        e, y = rows[r][s]
        if y == 0:
            return "zero"
        forms[(r, s)] = tuple(y * x for x in expand(e, k))
    for r in range(3):
        for s in range(3):
            lhs = [forms[(r, s)][i] - forms[(r, 0)][i] - forms[(0, s)][i] + forms[(0, 0)][i]
                   for i in range(k + 1)]
            if any(lhs):
                return "nonadditive"
    vals = list(forms.values())
    if len(set(vals)) < 9:
        return "repeat"
    if any(tuple(-x for x in v) in set(vals) for v in vals):
        return "opposite"
    mins = [min(rows[r][s][0][i] for r in range(3) for s in range(3)) for i in range(3)]
    return "ok" if mins == [0, 0, 0] else "unnormalized"


PLACES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def pencil_grids(k):
    """Gap forms P_u = w^g * (s + u t) in a plane holding three monomials.

    For generic u the only starts lie in that plane: Q = Y w^g w_i, Q + P_u =
    Y' w^g w_j, with Y, Y' linear in u.  Special u put P_u on a second plane and
    are already regular candidates.  If the other gap form lies in a pencil of
    the same g, all nine cells share w^g (a k=1 grid); for different g the two
    pencils share at most one monomial.  So the remaining case pairs a pencil
    with a regular candidate, and equal lambdas give linear equations in u.
    """
    mons = monomials(k)
    mset = set(mons)
    vec = {e: expand(e, k) for e in mons}
    cand = sorted(candidates(k, mons, vec))
    regular = {P: starts(P, k, mons, vec) for P in cand}
    out = []
    # (i, j) -> (Y, Y') as (const, coeff of u): Y w_i + s + u t = Y' w_j
    lin = {(0, 1): ((-1, 0), (0, 1)), (1, 0): ((0, -1), (1, 0)), (0, 2): ((-1, 1), (0, 1)),
           (2, 0): ((0, -1), (1, -1)), (1, 2): ((1, -1), (1, 0)), (2, 1): ((-1, 0), (-1, 1))}
    gs = {tuple(e[i] - PLACES[p][i] for i in range(3)) for e in mons for p in range(3)}
    for g in gs:
        if min(g) < 0 or any(tuple(g[i] + PLACES[p][i] for i in range(3)) not in mset for p in range(3)):
            continue
        plane = [tuple(g[i] + PLACES[p][i] for i in range(3)) for p in range(3)]
        pstarts = [(plane[i], lin[(i, j)][0], plane[j], lin[(i, j)][1]) for (i, j) in lin]
        for P2, st2 in regular.items():
            cols = []
            for (m, Y, m1, Y1) in pstarts:
                for (n, z, n2, z2) in st2:
                    if n == m:
                        cols.append((m, Y, m1, Y1, z, n2, z2))
            for trio in combinations(cols, 3):
                # lambda_s = Y_s(u) / z_s must agree; FREE z leaves lambda unconstrained
                eqs = []
                fixed = [(c[1], c[4]) for c in trio if c[4] != FREE]
                for (Ya, za), (Yb, zb) in zip(fixed, fixed[1:]):
                    # (Ya0 + Ya1 u) zb - (Yb0 + Yb1 u) za = 0
                    eqs.append((Ya[0] * zb - Yb[0] * za, Ya[1] * zb - Yb[1] * za))
                us = None
                ok = True
                for c0, c1 in eqs:
                    if c1 == 0:
                        if c0 != 0:
                            ok = False
                        continue
                    u = Fraction(-c0) / c1
                    if us is None or us == u:
                        us = u
                    else:
                        ok = False
                if not ok:
                    continue
                for u in ([us] if us is not None else RNG_VALUES[:2]):
                    lam = None
                    if fixed:
                        Ya, za = fixed[0]
                        lam = (Ya[0] + Ya[1] * u) / za
                    lam_used = lam if lam is not None else RNG_VALUES[2]
                    rows = [[], [], []]
                    for (m, Y, m1, Y1, z, n2, z2) in trio:
                        y0 = Y[0] + Y[1] * u
                        y1 = Y1[0] + Y1[1] * u
                        if z == FREE:      # P2 = z2 * m, row-2 coefficient y0 + lam*z2
                            y2 = y0 + lam_used * z2
                        else:
                            y2 = z2 * lam_used
                        rows[0].append((m, y0))
                        rows[1].append((m1, y1))
                        rows[2].append((n2, y2))
                    # rows 1 and 2 swapped give the symmetric case (pencil in the second gap)
                    out.append((g, P2, us, classify(rows, k), rows))
    return out


def main():
    from collections import Counter
    total = 0
    for k in range(2, KMAX + 1):
        pg = pencil_grids(k)
        kinds = Counter(x[3] for x in pg)
        print(f"k={k}: pencil gap forms paired with regular candidates: {dict(kinds)}")
        for g, P2, u, kind, rows in pg:
            if kind == "ok":
                print("    OK", g, P2, u, [[(e, str(y)) for e, y in row] for row in rows])
                total += 1
    for k in range(1, KMAX + 1):
        grids, families, ncand, nst = search(k)
        stats = Counter()
        good = []
        for entry in grids + families:
            # These two specializations describe only the sampled members of a family.
            kinds = {classify(grid_forms(*entry, trial=t), k) for t in range(2)}
            kind = kinds.pop() if len(kinds) == 1 else "mixed"
            stats[("fixed" if entry[5] == 0 else "family", kind)] += 1
            if kind in ("ok", "opposite") or kind == "mixed":
                good.append((kind, entry))
        print(f"k={k}: gap forms {ncand} ({nst} with >=3 starts); column triples: {dict(stats)}")
        for kind, entry in good[:10]:
            rows = grid_forms(*entry, trial=0)
            print("   ", kind, "free params", entry[5], [[(e, str(y)) for e, y in row] for row in rows])
        total += sum(1 for kind, _ in good if kind == "ok")
    print("distinct, non-opposite grids found in the fixed cases and samples:", total)


if __name__ == "__main__":
    main()
