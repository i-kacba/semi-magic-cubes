"""Numerical cross-check (80 digits, not a certificate; see twisted_cubic_sections_certificate.py) of the
non-extension of the real squarefree 3x2 grids (twisted cubic in root coordinates).

The Singular computation in twisted_cubic_hyperbolic.py leaves the configuration
    p = infinity, upper half-plane roots w_0, w_1, w_2 (rows) and v, with
    x^2 = (1+sqrt13)/2, b = (5+sqrt13)/6, c = (1+sqrt13)/6,
for the odd-one-out patterns 131, 223 and 300 (and the mirror x -> -x).
For every pattern, mirror and choice of row negations, this script rebuilds the real
binary cubics (x_m, y_m) with common x_m^3 - y_m^3, and for each pair of rows enumerates
all real binary cubics (X, Y) with X^3 - Y^3 = Delta = x_m^3 - x_n^3 by splitting the
roots of Delta. It reports how many real sections exist beyond the two given columns and
their negatives, and the smallest rank-test value among rejected splittings.

Run: python3 -B twisted_cubic_sections.py   (needs mpmath)
"""
import itertools
import mpmath as mp

mp.mp.dps = 80
SQ3 = mp.sqrt(3)
s13 = mp.sqrt(13)
XV = mp.sqrt((1 + s13) / 2)
B = (5 + s13) / 6
C = (1 + s13) / 6
EPS = mp.mpf(10) ** -50


def configurations():
    for sgn in (1, -1):
        x = sgn * XV
        yield '131', sgn, [mp.mpc(0, 1), mp.mpc(x, B), mp.mpc(2 * x, 1), mp.mpc(x, C)], (1, 3, 1)
        yield '223', sgn, [mp.mpc(0, 1), mp.mpc(2 * x, 1), mp.mpc(x, B), mp.mpc(x, C)], (2, 2, 3)
        # pattern 300: scale so that the symmetric pair has height 1 is not needed; use solution
        yv = (3 - (s13 - 2)) / 2 / 1   # y1 = y2 = (5 - sqrt13)/2 relative to w_0 = i
        y3 = (s13 - 2) / 3
        x2 = sgn * mp.sqrt((7 * s13 - 23) / 2)
        yield '300', sgn, [mp.mpc(0, 1), mp.mpc(-x2, yv), mp.mpc(x2, yv), mp.mpc(0, y3)], (3, 0, 0)


def polyfromroots(rs):
    p = [mp.mpc(1)]
    for r in rs:
        q = [mp.mpc(0)] * (len(p) + 1)
        for i, c in enumerate(p):
            q[i] += -r * c
            q[i + 1] += c
        p = q
    return p


def mul(p, q):
    r = [mp.mpc(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def cube(p):
    return mul(mul(p, p), p)


def pad(p, n):
    return list(p) + [mp.mpc(0)] * (n - len(p))


def sub(p, q):
    n = max(len(p), len(q))
    return [a - b for a, b in zip(pad(p, n), pad(q, n))]


def rcbrt(v):
    return mp.sign(v) * abs(v) ** (mp.mpf(1) / 3)


def rows_for(W, pat):
    rows = []
    for m in range(3):
        cm = pat[m]
        T1 = [mp.conj(W[n]) if n == cm else W[n] for n in range(4) if n != m]
        F = polyfromroots(T1)
        rows.append(([mp.re(c) + SQ3 * mp.im(c) for c in F], [mp.re(c) - SQ3 * mp.im(c) for c in F]))
    D = [sub(cube(x), cube(y)) for x, y in rows]
    k = max(range(len(D[0])), key=lambda i: abs(D[0][i]))
    rows = [tuple([rcbrt(mp.re(D[0][k] / d[k])) * c for c in f] for f in r) for r, d in zip(rows, D)]
    D = [sub(cube(x), cube(y)) for x, y in rows]
    err = max(abs(a - b) for d in D[1:] for a, b in zip(pad(D[0], 10), pad(d, 10)))
    return rows, err


def binary_roots(p):
    p = pad(p, 10)
    deg = 9
    while abs(p[deg]) < EPS:
        deg -= 1
    rs = list(mp.polyroots(p[:deg + 1][::-1], maxsteps=500, extraprec=500)) if deg > 0 else []
    return rs + ['inf'] * (9 - deg)


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def monic_binary(rs):
    return pad(polyfromroots([r for r in rs if r != 'inf']), 4)


def real_sections(Delta):
    """All real (X, Y) with X^3 - Y^3 = Delta, assuming Delta squarefree."""
    rs = binary_roots(Delta)
    real = [r for r in rs if r == 'inf' or abs(mp.im(r)) < EPS]
    up = [r for r in rs if r != 'inf' and mp.im(r) > EPS]
    assert len(real) + 2 * len(up) == 9
    allroots = [r for r in rs if r != 'inf']
    sep = min(abs(a - b) for a, b in itertools.combinations(allroots, 2))
    found, worst = [], mp.inf
    for k in range(len(up) + 1):
        if len(real) + 2 * k != 3:
            continue
        for P0 in itertools.combinations(range(len(up)), k):
            T0 = list(real) + [z for i in P0 for z in (up[i], mp.conj(up[i]))]
            rest = [i for i in range(len(up)) if i not in P0]
            for signs in itertools.product((0, 1), repeat=len(rest)):
                T1 = [up[i] if s == 0 else mp.conj(up[i]) for i, s in zip(rest, signs)]
                F0 = [mp.re(c) for c in monic_binary(T0)]
                F1 = monic_binary(T1)
                M = [F0, [mp.re(c) for c in F1], [mp.im(c) for c in F1]]
                nrm = max(abs(v) for row in M for v in row)
                minor = max(abs(det3([[r[c] for c in cols] for r in M]))
                            for cols in itertools.combinations(range(4), 3)) / nrm ** 3
                if minor > EPS:
                    worst = min(worst, minor)
                    continue
                A = mp.matrix([[M[1][i], M[2][i]] for i in range(4)])
                al, be = mp.lu_solve(A.T * A, A.T * mp.matrix(F0))
                G = [mp.mpc(be, al) * c for c in F1]
                X = [mp.re(c) + SQ3 * mp.im(c) for c in G]
                Y = [mp.re(c) - SQ3 * mp.im(c) for c in G]
                d = pad(sub(cube(X), cube(Y)), 10)
                kk = max(range(10), key=lambda i: abs(pad(Delta, 10)[i]))
                lam = rcbrt(mp.re(pad(Delta, 10)[kk] / d[kk]))
                found.append(([lam * c for c in X], [lam * c for c in Y]))
    return found, worst, len(real), sep


def same(f, g):
    return max(abs(a - b) for a, b in zip(pad(f, 4), pad(g, 4))) < mp.mpf(10) ** -40


neg = lambda f: [-c for c in f]
overall_new, overall_margin = 0, mp.inf
for name, sgn, W, pat in configurations():
    rows0, err = rows_for(W, pat)
    for flips in itertools.product((0, 1), repeat=3):
        R = [(x, y) if f == 0 else (neg(y), neg(x)) for (x, y), f in zip(rows0, flips)]
        parts = []
        for m, n in ((0, 1), (0, 2), (1, 2)):
            Delta = sub(cube(R[m][0]), cube(R[n][0]))
            secs, worst, nreal, sep = real_sections(Delta)
            known = [(R[m][0], R[n][0]), (R[m][1], R[n][1]), (neg(R[n][0]), neg(R[m][0])), (neg(R[n][1]), neg(R[m][1]))]
            new = [s for s in secs if not any(same(s[0], a) and same(s[1], b) for a, b in known)]
            overall_new += len(new)
            overall_margin = min(overall_margin, worst)
            parts.append(f'({m}{n}) real roots {nreal}, root separation {mp.nstr(sep, 3)}, sections {len(secs)}, new {len(new)}, '
                         f'min rejected minor {mp.nstr(worst, 3)}')
        print(f'pattern {name} mirror {sgn:+d} flips {flips} rows-consistency {mp.nstr(err, 3)}')
        for p in parts:
            print('   ', p)
print('TOTAL new real sections:', overall_new, ' smallest rejected minor:', mp.nstr(overall_margin, 5))
