#!/usr/bin/env python3
"""Mordell-Weil lift search on many corner fibers through the transposition quotient.

Modulo transposition the corner family (new row M0 - M1, new column M0' - M1') is the cover
Z^3 = M(a, b, e), s^2 = 3e(4a^3 + 4b^3 - e^3) of the plane (a : b : e), e = c + d
(witness_search_quotient_plane.py, report §8).  The ellipse fiber a + b = mu e, mu = x/y, has the
quotient cubic

    Gamma_mu:  Z^3 = C_mu(W, V),   M(yW, xV - yW, yV) = V^9 C_mu(W, V),   (a : b : e) = (yW : xV - yW : yV),

and a point of Gamma_mu comes from a rational corner grid (nine rational cubes) exactly when the lift
form 3e(4a^3 + 4b^3 - e^3) is a rational square; then c, d = (e +- sqrt(disc))/2 with
disc = (4a^3 + 4b^3 - e^3)/(3e).  Every Gamma_mu has the rational point O on the line a = b
(C_mu(x, 2y) is minus a cube; WitnessQuotientSection.lean), so its chord-tangent law with origin O
needs no Weierstrass model.

For each fiber the script finds small points of Gamma_mu (|W| <= --point-height, 1 <= V <= --point-height),
takes O*O and the smallest points as generators, forms every combination with coefficients
|n_i| <= --box (exact law), tests the lift, and rebuilds and checks the full grid of every lift
(ALERT on nine distinct positive cubes).  --check compares the model with the corner fibers of
witness_search_triple_contact_sieve.py at sample points.

--mw replaces the small-point search by the Jacobian: the covariants H, J of the binary cubic C_mu
satisfy J^2 = 4H^3 - 27 Delta C_mu^2, so (H/Z^2, J/Z^3) maps Gamma_mu to y^2 = x^3 - 432 Delta.  Every
point of a box of E(Q) (ellrank generators, coefficients <= --box, plus torsion) is pulled back
through the rational roots of J - Y C_mu, and each point of Gamma_mu found is tested for the lift.

Run:  /tmp/wss-venv/bin/python -B witness_search_quotient_mw.py --mu-height 6 --point-height 200 --gens 4 --box 2
      /tmp/wss-venv/bin/python -B witness_search_quotient_mw.py --mw --mu 3/4 4/3 3 --box 3
"""

import argparse
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np

import witness_search_quotient_plane as qp

pari = qp.pari
HERE = os.path.dirname(os.path.abspath(__file__))
PRIMES = [p for p in range(1009, 20000, 2) if p % 3 == 1 and all(p % q for q in range(3, int(p ** 0.5) + 1, 2))][:24]
CUBES = {}
for _p in PRIMES:
    _t = np.zeros(_p, dtype=bool)
    _r = np.arange(_p, dtype=np.int64)
    _t[(_r * _r % _p) * _r % _p] = True
    CUBES[_p] = _t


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


def qcbrt(q):
    q = Fraction(q)
    n, d = icbrt(q.numerator), icbrt(q.denominator)
    return Fraction(n, d) if n ** 3 == q.numerator and d ** 3 == q.denominator else None


def qsqrt(q):
    q = Fraction(q)
    if q < 0:
        return None
    n, d = math.isqrt(q.numerator), math.isqrt(q.denominator)
    return Fraction(n, d) if n * n == q.numerator and d * d == q.denominator else None


def cubic_coefficients():
    """C(W, V) = sum_i c_i(x, y) W^i V^(3-i), c_i polynomials in x, y (cached)."""
    path = os.path.join("/tmp", "wss_quotient_cubic_coeffs.txt")
    if os.path.exists(path):
        return [pari(line) for line in open(path).read().split("\n") if line.strip()]
    M, _ = qp.branch_form()
    x, y, W, V = pari("x"), pari("y"), pari("W"), pari("V")
    G = pari.simplify(pari.substvec(M, ["a", "b", "e"], [y * W, x * V - y * W, y * V]))
    Q, R = pari.divrem(G, V ** 9, "V")
    assert R == 0
    coeffs = [pari.simplify(pari.polcoef(pari.polcoef(Q, 3 - i, "V"), i, "W")) for i in range(4)]
    open(path, "w").write("\n".join(str(c) for c in coeffs) + "\n")
    return coeffs


class Fiber:
    def __init__(self, x, y, coeffs):
        self.x, self.y = x, y
        self.c = [int(pari.substvec(cf, ["x", "y"], [x, y])) for cf in coeffs]

    def C(self, W, V):
        return sum(self.c[i] * W ** i * V ** (3 - i) for i in range(4))

    def F(self, p):
        W, Z, V = p
        return Z ** 3 - self.C(W, V)

    def grad(self, p):
        W, Z, V = p
        c = self.c
        dW = -sum(i * c[i] * W ** (i - 1) * V ** (3 - i) for i in range(1, 4))
        dV = -sum((3 - i) * c[i] * W ** i * V ** (2 - i) for i in range(0, 3))
        return (dW, 3 * Z * Z, dV)

    def lift_form(self, W, V):
        x, y = self.x, self.y
        a, b, e = y * W, x * V - y * W, y * V
        return 3 * e * (4 * a ** 3 + 4 * b ** 3 - e ** 3)


def prim(p):
    g = math.gcd(*p)
    if g == 0:
        return None
    q = [v // g for v in p]
    for v in reversed(q):
        if v:
            if v < 0:
                q = [-w for w in q]
            break
    return tuple(q)


class Law:
    def __init__(self, fib, O):
        self.f = fib
        self.O = O
        self.OO = self.third(O, O)

    def third(self, R, S):
        f = self.f
        if R is None or S is None:
            return None
        if R == S:
            g = f.grad(R)
            Sd = next((c for c in [(g[1], -g[0], 0), (g[2], 0, -g[0]), (0, g[2], -g[1])]
                       if any(c) and prim(c) != R), None)
            if Sd is None:
                return None
            vals = [f.F(tuple(R[i] + l * Sd[i] for i in range(3))) for l in range(4)]
            a3 = Fraction(vals[3] - 3 * vals[2] + 3 * vals[1] - vals[0], 6)
            a2 = Fraction(vals[2] - 2 * vals[1] + vals[0], 2) - 3 * a3
            if a3 == 0:
                return None
            lam = -a2 / a3
            T = [R[i] * lam.denominator + lam.numerator * Sd[i] for i in range(3)]
            return prim(T)
        gR, gS = f.grad(R), f.grad(S)
        D1 = sum(S[i] * gR[i] for i in range(3))
        D2 = sum(R[i] * gS[i] for i in range(3))
        return prim([D2 * R[i] - D1 * S[i] for i in range(3)])

    def add(self, R, S):
        return self.third(self.O, self.third(R, S))

    def neg(self, R):
        return self.third(self.OO, R)

    def mul(self, P, n):
        if n < 0:
            P, n = self.neg(P), -n
        acc = self.O
        for _ in range(n):
            acc = self.add(acc, P)
        return acc


def small_points(fib, H):
    pts = []
    for V in range(1, H + 1):
        Ws = np.arange(-H, H + 1, dtype=np.int64)
        Ws = Ws[np.gcd(Ws, V) == 1]
        for p in PRIMES[:12]:
            if len(Ws) == 0:
                break
            cp = [c % p for c in fib.c]
            Wp, Vp = Ws % p, V % p
            val = np.zeros(len(Ws), dtype=np.int64)
            for i in range(3, -1, -1):
                val = (val * Wp + cp[i] * pow(Vp, 3 - i, p)) % p
            Ws = Ws[CUBES[p][val]]
        for W in Ws.tolist():
            v = fib.C(W, V)
            z = icbrt(v)
            if z ** 3 == v:
                pts.append((W, z, V))
    return pts


def grid_from(fib, P):
    """Nine-cell grid of a lifting point P = (W : Z : V) of Gamma_mu (exact), or None."""
    W, Z, V = P
    x, y = fib.x, fib.y
    a, b, e = Fraction(y * W), Fraction(x * V - y * W), Fraction(y * V)
    if e == 0 or a + b == 0:
        return None
    r = qsqrt((4 * a ** 3 + 4 * b ** 3 - e ** 3) / (3 * e))
    if r is None:
        return None
    c, d = (e + r) / 2, (e - r) / 2
    lam = e / (a + b)
    if lam ** 3 == 1:
        return None
    kap = (2 * lam ** 3 + 1) / (lam ** 3 - 1)
    A0 = lam * ((lam ** 3 + 2) * a + (lam ** 3 - 1) * b) / (lam ** 3 - 1)
    u, s = kap * c - A0, kap * d - A0
    u2, s2 = qcbrt(u ** 3 + c ** 3 - a ** 3), qcbrt(s ** 3 + d ** 3 - a ** 3)
    z = qcbrt(u ** 3 + s ** 3 - a ** 3)
    if u2 is None or s2 is None:
        return {"error": "row/column cube root not rational", "P": [str(v) for v in P]}
    grid = [[a, c, s], [d, b, s2], [u, u2, z]]
    flat = [v for row in grid for v in row]
    cubes = [v ** 3 for v in flat if v is not None]
    return {"grid": [[str(v) for v in row] for row in grid], "nine_cubes": z is not None,
            "distinct": z is not None and len(set(cubes)) == 9,
            "positive": z is not None and all(v > 0 for v in flat)}


def norms(height):
    out = set()
    for R in range(1, height + 1):
        for X in range(0, 2 * R + 1):
            for Y in range(1, 2 * R + 1):
                mu = Fraction(X * X + 3 * Y * Y, R * R)
                if mu != 1 and max(mu.numerator, mu.denominator) <= 10 ** 5:
                    out.add(mu)
    return sorted(out, key=lambda m: (max(m.numerator, m.denominator), m))


def run_fiber(mu, coeffs, H, ngens, box):
    fib = Fiber(mu.numerator, mu.denominator, coeffs)
    x, y = fib.x, fib.y
    Zo = icbrt(fib.C(x, 2 * y))
    O = prim((x, Zo, 2 * y))
    assert fib.F(O) == 0, "section O not on the cubic"
    law = Law(fib, O)
    pts = [p for p in small_points(fib, H) if p != O]
    pts = sorted(set(pts), key=lambda p: max(abs(p[0]), abs(p[2])))
    gens = []
    for p in [law.OO] + pts:
        if p is None or p == O or p in gens or law.neg(p) in gens:
            continue
        gens.append(p)
        if len(gens) >= ngens:
            break
    rec = {"mu": str(mu), "small_points": len(pts), "gens": len(gens), "combos": 0, "lifts": 0, "grids": []}
    mults = [{n: law.mul(g, n) for n in range(-box, box + 1)} for g in gens]
    seen = set()
    for coeff in itertools.product(range(-box, box + 1), repeat=len(gens)):
        if not any(coeff):
            continue
        P = O
        for m, n in zip(mults, coeff):
            if P is None:
                break
            P = law.add(P, m[n]) if n else P
        if P is None or P in seen:
            continue
        seen.add(P)
        rec["combos"] += 1
        W, Z, V = P
        if V == 0:
            continue
        L = fib.lift_form(W, V)
        if L < 0 or math.isqrt(L) ** 2 != L:
            continue
        rec["lifts"] += 1
        g = grid_from(fib, P)
        rec["grids"].append({"coeff": list(coeff), "P": [str(v) for v in P], **(g or {"grid": None})})
        if g and g.get("nine_cubes") and g.get("distinct") and g.get("positive"):
            print(json.dumps({"ALERT": "nine distinct positive cubes", "mu": str(mu), **g}),
                  file=sys.stderr, flush=True)
    return rec


def check_model(coeffs):
    """N(t) of the corner fiber equals V^9 C(W, V) / ((a + b)^3 - e^3)^3 at sample points."""
    import witness_search_triple_contact_sieve as ts
    ok = True
    for mu in (Fraction(3, 4), Fraction(7, 9), Fraction(9, 16)):
        fibc = ts.fiber(mu, (1, -1), (1, -1))
        fib = Fiber(mu.numerator, mu.denominator, coeffs)
        for t in (Fraction(1), Fraction(2), Fraction(-1, 3)):
            vals = [Fraction(int(pari.numerator(v)), int(pari.denominator(v)))
                    for v in (pari.subst(f, "t", pari(t.numerator) / t.denominator) for f in fibc["cells"])]
            a, c, s, d, b = vals[0], vals[1], vals[2], vals[3], vals[4]
            Nv = pari.subst(fibc["N"], "t", pari(t.numerator) / t.denominator)
            N = Fraction(int(pari.numerator(Nv)), int(pari.denominator(Nv)))
            e = c + d
            W, V = a / fib.y, e / fib.y                 # a = yW, e = yV
            lhs = V ** 9 * fib.C(W, V) / ((a + b) ** 3 - e ** 3) ** 3
            ok &= (lhs == N) and (a + b == mu * e)
            ok &= qsqrt(fib.lift_form(W, V)) is not None
    return ok


def binary_cubic(fib):
    """f, Hessian H, cubic covariant J (Jacobian of f and H) and discriminant of C_mu."""
    A, B, C, D = fib.c[3], fib.c[2], fib.c[1], fib.c[0]
    Wv, Vv = pari("W"), pari("V")
    f = A * Wv ** 3 + B * Wv ** 2 * Vv + C * Wv * Vv ** 2 + D * Vv ** 3
    H = (B * B - 3 * A * C) * Wv ** 2 + (B * C - 9 * A * D) * Wv * Vv + (C * C - 3 * B * D) * Vv ** 2
    J = pari.deriv(f, "W") * pari.deriv(H, "V") - pari.deriv(f, "V") * pari.deriv(H, "W")
    Delta = B * B * C * C - 4 * A * C ** 3 - 4 * B ** 3 * D - 27 * A * A * D * D + 18 * A * B * C * D
    return f, H, J, int(Delta)


def run_fiber_mw(mu, coeffs, box, effort):
    """Points of Gamma_mu pulled back from a box of E(Q), E: y^2 = x^3 - 432 Delta.

    For (W : V : Z) on Gamma, (X, Y) = (H/Z^2, J/Z^3) satisfies Y^2 = 4X^3 - 27 Delta (syzygy
    J^2 = 4H^3 - 27 Delta f^2); x = 4X, y = 4Y.  Conversely a point (X, Y) pulls back to the
    rational roots (W : V) of J - Y f, with Z = f X / H."""
    fib = Fiber(mu.numerator, mu.denominator, coeffs)
    f, H, J, Delta = binary_cubic(fib)
    k = -432 * Delta
    fa = pari.factor(k)
    u = 1
    for p_, e_ in zip(fa[0], fa[1]):
        u *= int(p_) ** (int(e_) // 6)
    k1 = k // u ** 6
    E1 = pari.ellinit([0, 0, 0, 0, k1])
    t0 = time.time()
    r = pari.ellrank(E1, effort)
    gens = list(r[3])
    tors = [P for P in pari.elltors(E1)[2]]
    rec = {"mu": str(mu), "k_digits": len(str(abs(k1))), "rank_bounds": [int(r[0]), int(r[1])],
           "generators": len(gens), "torsion": len(tors), "ellrank_seconds": round(time.time() - t0, 1),
           "e_points": 0, "gamma_points": 0, "lifts": 0, "grids": []}
    seen = set()
    for coeff in itertools.product(range(-box, box + 1), repeat=len(gens)):
        for T in [[0]] + tors:
            P = T
            for g, n in zip(gens, coeff):
                if n:
                    P = pari.elladd(E1, P, pari.ellmul(E1, g, n))
            if len(P) < 2:
                continue
            rec["e_points"] += 1
            X, Y = pari(u) ** 2 * P[0] / 4, pari(u) ** 3 * P[1] / 4
            g = pari.subst(pari.simplify(J - Y * f), "V", 1)
            if pari.poldegree(g, "W") < 1:
                continue
            fac = pari.factor(pari.Pol(g, "W"))
            for h in fac[0]:
                if pari.poldegree(h, "W") != 1:
                    continue
                Wr = -pari.polcoef(h, 0, "W") / pari.polcoef(h, 1, "W")
                Hv = pari.substvec(H, ["W", "V"], [Wr, 1])
                fv = pari.substvec(f, ["W", "V"], [Wr, 1])
                if Hv == 0 or (fv * X / Hv) ** 3 != fv:
                    continue
                w = Fraction(str(Wr))
                if w in seen:
                    continue
                seen.add(w)
                rec["gamma_points"] += 1
                L = fib.lift_form(w.numerator, w.denominator)
                if L < 0 or math.isqrt(L) ** 2 != L:
                    continue
                rec["lifts"] += 1
                gr = grid_from(fib, (w.numerator, None, w.denominator))
                rec["grids"].append({"coeff": list(coeff), "w": str(w), **(gr or {"grid": None})})
                if gr and gr.get("nine_cubes") and gr.get("distinct") and gr.get("positive"):
                    print(json.dumps({"ALERT": "nine distinct positive cubes", "mu": str(mu), **gr}),
                          file=sys.stderr, flush=True)
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mu-height", type=int, default=4)
    ap.add_argument("--mu", nargs="*")
    ap.add_argument("--point-height", type=int, default=150)
    ap.add_argument("--gens", type=int, default=4)
    ap.add_argument("--box", type=int, default=2)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--mw", action="store_true", help="pull points back from E(Q) (ellrank) instead of a box")
    ap.add_argument("--effort", type=int, default=1)
    ap.add_argument("--shard", default="0/1")
    args = ap.parse_args()
    coeffs = cubic_coefficients()
    if args.check:
        print(json.dumps({"model_check": check_model(coeffs)}), flush=True)
        return
    mus = [Fraction(m) for m in args.mu] if args.mu else norms(args.mu_height)
    k, n = map(int, args.shard.split("/"))
    for mu in mus[k::n]:
        t0 = time.time()
        if args.mw:
            rec = run_fiber_mw(mu, coeffs, args.box, args.effort)
        else:
            rec = run_fiber(mu, coeffs, args.point_height, args.gens, args.box)
        rec["seconds"] = round(time.time() - t0, 1)
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
