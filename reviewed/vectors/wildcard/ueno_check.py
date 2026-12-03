#!/usr/bin/env python3
"""Checks for the Ueno locus of the transversal surface Z in E^3.

E : Y^2 = X^3 + b0^2,  T = (0, b0) of order 3,  f = (Y + b0)/(Y - b0),  div f = 3[-T] - 3[T].
Z = closure of { (U1,U2,U3) : f(U1) f(U2) f(U3) = 1 }.

(1) f(P) f(P+T) f(P-T) = -1 identically (so a full coset of <T> never lies on Z).
(2) Exhaustive search, over a finite field F_p with p = 1 mod 3, for elliptic cosets
    t -> (U_i + alpha_i t) contained in Z, slopes alpha_i in {0, +-1, +-lambda, +-2}
    (lambda = 1 - omega), all base points U in E(F_p)^3.
    A coset is accepted only if the identity holds at more points than the degree of the
    function, so every accepted coset is a genuine identity over the algebraic closure.
(3) The grid identity sum_{i<j} Y_i Y_j = -16 D on rational transversal triples.

Standard library + numpy.  Run:  nice -n 19 python3 -B ueno_check.py
"""
import itertools
import random
import sys
from fractions import Fraction as Fr

import numpy as np

INF = None


def curve(p, b0):
    """Group E(F_p) of y^2 = x^3 + b0^2 as index tables."""
    k = b0 * b0 % p
    pts = [INF]
    sq = {}
    for y in range(p):
        sq.setdefault(y * y % p, []).append(y)
    for x in range(p):
        for y in sq.get((x * x * x + k) % p, []):
            pts.append((x, y))
    idx = {P: i for i, P in enumerate(pts)}

    def add(P, Q):
        if P is INF:
            return Q
        if Q is INF:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and (y1 + y2) % p == 0:
            return INF
        if P == Q:
            m = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
        else:
            m = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (m * m - x1 - x2) % p
        return (x3, (m * (x1 - x3) - y1) % p)

    n = len(pts)
    A = np.zeros((n, n), dtype=np.int32)
    for i, P in enumerate(pts):
        for j, Q in enumerate(pts):
            A[i, j] = idx[add(P, Q)]
    return pts, idx, A, add


def run_prime(p, b0, report):
    assert p % 3 == 1
    w = next(z for z in range(2, p) if pow(z, 3, p) == 1)      # omega in F_p
    pts, idx, A, add = curve(p, b0)
    n = len(pts)
    T = idx[(0, b0 % p)]
    Tm = idx[(0, (-b0) % p)]
    neg = np.array([idx[INF] if P is INF else idx[(P[0], (-P[1]) % p)] for P in pts])
    om = np.array([idx[INF] if P is INF else idx[(w * P[0] % p, P[1])] for P in pts])

    # f values: 1 at O, a code for 0 / infinity (kept apart), else (Y+b0)/(Y-b0)
    ZERO, POLE = -1, -2
    fv = np.zeros(n, dtype=np.int64)
    for i, P in enumerate(pts):
        if P is INF:
            fv[i] = 1
        elif i == T:
            fv[i] = POLE
        elif i == Tm:
            fv[i] = ZERO
        else:
            fv[i] = (P[1] + b0) * pow(P[1] - b0, -1, p) % p

    # (1) f(P) f(P+T) f(P-T) = -1
    bad = 0
    for i in range(n):
        tri = [i, A[i, T], A[i, Tm]]
        vals = [fv[j] for j in tri]
        if any(v < 0 for v in vals):
            continue
        if vals[0] * vals[1] * vals[2] % p != p - 1:
            bad += 1
    report.append(f"p={p} b0={b0} #E={n}: f(P)f(P+T)f(P-T) = -1 failures: {bad}")

    # endomorphism tables for the slope set
    def mul_table(a, b):                      # a + b*omega acting on points
        out = np.zeros(n, dtype=np.int32)
        for i in range(n):
            def times(k, j):
                r = idx[INF]
                base = j if k >= 0 else neg[j]
                for _ in range(abs(k)):
                    r = A[r, base]
                return r
            out[i] = A[times(a, i), times(b, om[i])]
        return out
    slopes = {
        "0": mul_table(0, 0), "1": mul_table(1, 0), "-1": mul_table(-1, 0),
        "l": mul_table(1, -1), "-l": mul_table(-1, 1), "2": mul_table(2, 0), "-2": mul_table(-2, 0),
    }
    norm = {"0": 0, "1": 1, "-1": 1, "l": 3, "-l": 3, "2": 4, "-2": 4}

    # (2) exhaustive coset search
    found = {}
    order = list(range(n))
    random.Random(1).shuffle(order)
    for names in itertools.product(slopes, repeat=3):
        nz = [s for s in names if s != "0"]
        if not nz or nz[0].startswith("-"):
            continue                                   # normalise t -> -t
        deg = 3 * sum(norm[s] for s in names)
        alive = np.ones((n, n, n), dtype=bool)
        # constant coordinates must not sit on a zero or pole of f
        for ax, s in enumerate(names):
            if s == "0":
                sh = [1, 1, 1]
                sh[ax] = n
                ok = np.ones(n, dtype=bool)
                ok[T] = ok[Tm] = False
                alive &= ok.reshape(sh)
        valid = np.zeros((n, n, n), dtype=np.int32)
        for t in order:
            g = []
            for ax, s in enumerate(names):
                img = A[:, slopes[s][t]]                 # U -> U + alpha t
                v = fv[img]
                sh = [1, 1, 1]
                sh[ax] = n
                g.append(v.reshape(sh))
            defined = (g[0] >= 0) & (g[1] >= 0) & (g[2] >= 0)
            prod = (np.where(g[0] >= 0, g[0], 1) * np.where(g[1] >= 0, g[1], 1)) % p
            prod = (prod * np.where(g[2] >= 0, g[2], 1)) % p
            alive &= (~defined) | (prod == 1)
            valid += (alive & defined)
            if not alive.any():
                break
        hits = np.argwhere(alive & (valid > deg))
        if len(hits):
            found[names] = hits
    # classify
    total = 0
    unexplained = 0
    for names, hits in found.items():
        for U in hits:
            total += 1
            zero_axes = [ax for ax in range(3) if names[ax] == "0"]
            ok = False
            if len(zero_axes) == 1:
                l = zero_axes[0]
                i, j = [ax for ax in range(3) if ax != l]
                si, sj = names[i], names[j]
                opposite = (sj == "-" + si) or (si == "-" + sj)
                # U_l = O and U_j = -omega^k U_i with slopes opposite
                cands = {int(neg[U[i]]), int(neg[om[U[i]]]), int(neg[om[om[U[i]]]])}
                if U[l] == idx[INF] and opposite and int(U[j]) in cands:
                    ok = True
            if not ok:
                unexplained += 1
                if unexplained <= 5:
                    report.append(f"   UNEXPLAINED coset slopes={names} base={[pts[int(u)] for u in U]}")
    report.append(f"p={p}: cosets found {total} (over {len(found)} slope triples); "
                  f"not of type (I) [U_l = O, U_j = -omega^k U_i, opposite slopes]: {unexplained}")
    return unexplained == 0 and bad == 0


def grid_identity(report):
    # rational transversal triples from Boyer's eight-cube grid (transversal through the non-cube cell)
    c = [[72, 165, 618], [115, 178, 619], [675, 678, None]]
    P = [0, 1147627, 307173627]
    Q = [-373248, -4492125, -236029032]
    e1 = lambda v: sum(v)
    e2 = lambda v: v[0]*v[1] + v[0]*v[2] + v[1]*v[2]
    e3 = lambda v: v[0]*v[1]*v[2]
    S, E2, E3 = e1(P) - e1(Q), e2(P) - e2(Q), e3(P) - e3(Q)
    D = E2 * E2 - 4 * S * E3
    ok = True
    for perm in itertools.permutations(range(3)):
        if perm[2] != 2:
            continue                                  # transversal must contain cell (2,2)
        # pair products of the roots of opposite off-transversal cells
        prs = []
        for i in range(3):
            for k in range(i + 1, 3):
                prs.append(c[i][perm[k]] * c[k][perm[i]])
        a, b, cc = prs
        Av, Bv, Cv = a**3, b**3, cc**3
        lam = Av*Av + Bv*Bv + Cv*Cv - 2*Av*Bv - 2*Bv*Cv - 2*Cv*Av
        Y = [4*(Av - Bv - Cv), 4*(Bv - Av - Cv), 4*(Cv - Av - Bv)]
        X = [4*b*cc, 4*a*cc, 4*a*b]
        on_curve = all(y*y == x**3 + 16*D for x, y in zip(X, Y))
        s1, s2, s3 = a + b + cc, a*b + b*cc + cc*a, a*b*cc
        H, N = s1*s1 - s2, s1**3 - s1*s2 - s3
        ident = (Y[0]*Y[1] + Y[0]*Y[2] + Y[1]*Y[2] == -16*D)
        report.append(f"transversal {perm}: lambda(a^3,b^3,c^3)==D {lam == D}; points on E_16D {on_curve}; "
                      f"sum YiYj == -16D {ident}; D == 4H^3-3N^2 {D == 4*H**3 - 3*N*N}")
        ok &= (lam == D) and on_curve and ident and (D == 4*H**3 - 3*N*N)
    return ok


def main():
    report = []
    ok = grid_identity(report)
    for p, b0 in [(61, 1), (67, 2), (73, 3)]:
        ok &= run_prime(p, b0, report)
    print("\n".join(report))
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
