#!/usr/bin/env python3
"""Lift search on the mu = 3/4 ellipse fiber through its elliptic quotient.

The fiber X: y^3 = F(t) (genus 4, F the sextic of WitnessTripleContact.lean) has the rational
involution sigma(t) = (37t + 141)/(259t - 37) with F(sigma t)(7t - 1)^6 = (1024/37)^3 F(t).  With
w = t + sigma(t) = (7t^2 + 141/37)/(7t - 1) one has F(t) = (7t - 1)^3 G(w), G = 37^2 P1(w)/7^3, so
(t, y) -> (w, 7y/(7t - 1)) maps X onto the plane cubic

    Gamma:  Z^3 = 1369 (976859568557 W^3 - 355596342594 W^2 V - 1732168616484 W V^2 - 169324700120 V^3).

A point of Gamma lifts to X exactly when 7t^2 - 7wt + w + 141/37 = 0 has a rational root, i.e. when
Q(W, V) = 37 (1813 W^2 - 1036 W V - 3948 V^2) is a rational square (w = W/V).

Gamma has the rational point P0 = (-2 : -895104 : 25); its Jacobian is J: y^2 = x^3 + k,
k = 30875270770694991653714997, of rank 6 (PARI ellrank 2-descent bounds 6, 6) with five
independent generators found.  Magma (public calculator, EllipticCurve(Gamma, P0)) gives the map
psi: E -> Gamma from a Weierstrass model E; E ~ J by an affine change fitted here from the five
generator images.  The search enumerates sum n_i G_i over a coefficient box, maps each point to
Gamma modulo many primes, keeps those where Q(W, V) is a square modulo every prime, and checks
survivors exactly with the chord-tangent law of Gamma itself (origin P0 = psi(O), generators the
Magma images psi(G_i)); this also covers the base points of psi's defining polynomials.  An exact
lift gives t on the fiber and raises an ALERT for the witness test.

Inputs: witness_search_quotient_magma_{gens,map}.m and their .out.txt (Magma calculator output).
Run:  /tmp/wss-venv/bin/python -B witness_search_quotient_lift.py --box 12
"""

import argparse
import itertools
import json
import math
import os
import re
import sys
import time
from fractions import Fraction

import numpy as np

import cypari2

pari = cypari2.Pari()
pari.allocatemem(1 << 31)

K = 30875270770694991653714997
GENS = [(-290337261, 2530035735696), (-261949677, 3591782829792), (3105000003, 173107648538532),
        (5806233363, 442462001284512), (Fraction(40086847227, 121), Fraction(10913990929048080, 1331))]
P1 = [976859568557, -355596342594, -1732168616484, -169324700120]
HERE = os.path.dirname(os.path.abspath(__file__))
MAGMA_OUT = os.path.join(HERE, "witness_search_quotient_magma_map.out.txt")
MAGMA_GENS = os.path.join(HERE, "witness_search_quotient_magma_gens.out.txt")


def parse_frac(s):
    s = s.replace("\\\n", "").replace("\n", "").replace(" ", "")
    return Fraction(s)


def load_psi():
    text = open(MAGMA_OUT).read().replace("\\\n", "")
    forms = {1: [], 2: [], 3: []}
    for m in re.finditer(r"MON (\d) \[ (\d+), (\d+), (\d+) \]\n([-0-9/]+)", text):
        i, ex, ey, ez, c = int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)), m.group(5)
        forms[i].append(((ex, ey, ez), Fraction(c)))
    return [forms[1], forms[2], forms[3]]


def load_gen_images():
    """(x_J, x_E, y_E) and Gamma points printed by Magma for the five generators."""
    text = open(MAGMA_GENS).read().replace("\\\n", "")
    out = []
    for m in re.finditer(r"GEN \(([^)]*)\)\s*\(([^)]*)\)\s*\(([^)]*)\)", text, re.S):
        parts = [[Fraction(x.strip()) for x in g.replace("\n", " ").split(":")] for g in m.groups()]
        out.append(parts)
    return out


def fit_affine(images):
    """x_E = a x_J + b, y_E = g y_J, fitted on two generators and checked on all."""
    (xj1, yj1, _), (xe1, ye1, _), _ = images[0]
    (xj2, yj2, _), (xe2, ye2, _), _ = images[1]
    a = (xe1 - xe2) / (xj1 - xj2)
    b = xe1 - a * xj1
    g = ye1 / yj1
    for (xj, yj, _), (xe, ye, _), _ in images:
        assert a * xj + b == xe and g * yj == ye, "affine fit fails"
    return a, b, g


def psi_eval(forms, x, y):
    return [sum(c * x ** ex * y ** ey for (ex, ey, ez), c in f) for f in forms]


def lift_t(W, V):
    """Rational roots t of 7t^2 - 7wt + w + 141/37 = 0, w = W/V."""
    if V == 0:
        return []
    w = Fraction(W) / V
    disc = 49 * w * w - 28 * (w + Fraction(141, 37))
    if disc < 0:
        return []
    num, den = disc.numerator, disc.denominator
    rn, rd = int(pari.sqrtint(num)), int(pari.sqrtint(den))
    if rn * rn != num or rd * rd != den:
        return []
    r = Fraction(rn, rd)
    return [(7 * w + r) / 14, (7 * w - r) / 14]


# ---- exact chord-tangent law on Gamma (origin P0) ------------------------------------------------

def gamma_form(pt):
    W, Z, V = pt
    return Z ** 3 - 1369 * (P1[0] * W ** 3 + P1[1] * W ** 2 * V + P1[2] * W * V ** 2 + P1[3] * V ** 3)


def gamma_grad(pt):
    W, Z, V = pt
    return (-1369 * (3 * P1[0] * W ** 2 + 2 * P1[1] * W * V + P1[2] * V ** 2), 3 * Z ** 2,
            -1369 * (P1[1] * W ** 2 + 2 * P1[2] * W * V + 3 * P1[3] * V ** 2))


def primitive(pt):
    pt = [Fraction(x) for x in pt]
    den = 1
    for x in pt:
        den = den * x.denominator // math.gcd(den, x.denominator)
    q = [int(x * den) for x in pt]
    g = math.gcd(*q)
    q = [x // g for x in q]
    sign = next(1 if x > 0 else -1 for x in reversed(q) if x)
    return tuple(sign * x for x in q)


def gamma_third(R, S):
    """Third intersection of the line RS (the tangent if R = S) with Gamma."""
    if R == S:
        g = gamma_grad(R)
        Sd = next(c for c in [(g[1], -g[0], 0), (g[2], 0, -g[0]), (0, g[2], -g[1])]
                  if any(c) and primitive(c) != R)
        vals = [gamma_form(tuple(R[i] + l * Sd[i] for i in range(3))) for l in range(4)]
        a3 = Fraction(vals[3] - 3 * vals[2] + 3 * vals[1] - vals[0], 6)
        a2 = Fraction(vals[2] - 2 * vals[1] + vals[0], 2) - 3 * a3
        return primitive(tuple(R[i] - a2 / a3 * Sd[i] for i in range(3)))
    D1 = sum(S[i] * gamma_grad(R)[i] for i in range(3))
    D2 = sum(R[i] * gamma_grad(S)[i] for i in range(3))
    return primitive(tuple(D2 * R[i] - D1 * S[i] for i in range(3)))


class GammaLaw:
    def __init__(self, origin):
        self.O = primitive(origin)
        self.OO = gamma_third(self.O, self.O)

    def add(self, R, S):
        return gamma_third(self.O, gamma_third(R, S))

    def neg(self, R):
        return gamma_third(self.OO, R)

    def mul(self, R, n):
        if n < 0:
            R, n = self.neg(R), -n
        acc = self.O
        while n:
            if n & 1:
                acc = self.add(acc, R)
            R = self.add(R, R)
            n >>= 1
        return acc


# ---- modular pipeline -------------------------------------------------------------------------

def modpow(a, e, p):
    result = np.ones_like(a)
    base = a % p
    e = np.broadcast_to(e, a.shape).copy()
    while np.any(e):
        bit = (e & 1).astype(bool)
        result = np.where(bit, result * base % p, result)
        base = base * base % p
        e >>= 1
    return result


def ec_add(P, Q, p):
    x1, y1, i1 = P
    x2, y2, i2 = Q
    same = x1 == x2
    opp = same & ((y1 + y2) % p == 0)
    dbl = same & ~opp
    num = np.where(dbl, 3 * x1 * x1 % p, (y2 - y1) % p)
    den = np.where(dbl, 2 * y1 % p, (x2 - x1) % p)
    den = np.where(den == 0, 1, den)
    lam = num * modpow(den, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (np.where(i1, x2, np.where(i2, x1, x3)), np.where(i1, y2, np.where(i2, y1, y3)),
            np.where(i1, i2, np.where(i2, i1, opp)))


def red(q, p):
    q = Fraction(q)
    return q.numerator % p * pow(q.denominator % p, -1, p) % p


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--box", type=int, default=6)
    ap.add_argument("--primes", type=int, default=48)
    args = ap.parse_args()
    forms = load_psi()
    images = load_gen_images()
    a, b, g = fit_affine(images)
    # exact consistency: generator images on Gamma reproduce Magma's points and lie on Gamma
    for (xj, yj, _), (xe, ye, _), gam in images:
        W, Zc, Vv = psi_eval(forms, a * xj + b, g * yj)
        assert W / Vv == gam[0] / gam[2] and Zc / Vv == gam[1] / gam[2]
        assert Zc ** 3 == 1369 * (P1[0] * W ** 3 + P1[1] * W ** 2 * Vv + P1[2] * W * Vv ** 2 + P1[3] * Vv ** 3)
    print(json.dumps({"psi_terms": [len(f) for f in forms], "affine": [str(a), str(b), str(g)],
                      "check": "generator images reproduce Magma and lie on Gamma"}), flush=True)
    B = args.box
    r = len(GENS)
    vecs = np.array(list(itertools.product(range(-B, B + 1), repeat=r)), dtype=np.int64)
    vecs = vecs[np.any(vecs != 0, axis=1)]
    bad = 6 * K * 37 * 1813
    for x in (a, b, g):
        bad *= x.numerator * x.denominator
    for f in forms:
        for _, c in f:
            bad *= c.denominator
    primes = [p for p in range(1009, 1 << 20, 2) if all(p % q for q in range(3, int(p ** 0.5) + 1, 2))
              and bad % p][: args.primes]
    pr = np.array(primes, dtype=np.int64)[None, :]
    L = len(primes)
    # multiples k G_i (k = 0..B) mod every prime, vectorized over primes
    tables = []
    for gx, gy in GENS:
        gpt = (np.array([[red(gx, p) for p in primes]], dtype=np.int64),
               np.array([[red(gy, p) for p in primes]], dtype=np.int64), np.zeros((1, L), bool))
        cur = (np.zeros((1, L), np.int64), np.zeros((1, L), np.int64), np.ones((1, L), bool))
        tx, ty, ti = [cur[0]], [cur[1]], [cur[2]]
        for _ in range(B):
            cur = ec_add(cur, gpt, pr)
            tx.append(cur[0]); ty.append(cur[1]); ti.append(cur[2])
        tables.append((np.concatenate(tx), np.concatenate(ty), np.concatenate(ti)))
    sq = {}
    for p in primes:
        t = np.zeros(p, bool)
        rr = np.arange(p, dtype=np.int64)
        t[rr * rr % p] = True
        sq[p] = t
    A_ = np.array([red(a, p) for p in primes], dtype=np.int64)[None, :]
    B_ = np.array([red(b, p) for p in primes], dtype=np.int64)[None, :]
    G_ = np.array([red(g, p) for p in primes], dtype=np.int64)[None, :]
    fcoef = [[(e, np.array([red(c, p) for p in primes], dtype=np.int64)[None, :]) for e, c in f] for f in forms]
    survivors = []
    t0 = time.time()
    chunk = 200000
    for s0 in range(0, len(vecs), chunk):
        V_ = vecs[s0:s0 + chunk]
        acc = None
        for i in range(r):
            idx = np.abs(V_[:, i])
            tx, ty, ti = tables[i]
            term = (tx[idx], np.where(V_[:, i:i + 1] < 0, (-ty[idx]) % pr, ty[idx]), ti[idx])
            acc = term if acc is None else ec_add(acc, term, pr)
        X, Y, I = acc
        xe = (A_ * X + B_) % pr
        ye = G_ * Y % pr
        comps = []
        for f in fcoef:
            val = np.zeros_like(xe)
            for (ex, ey, ez), c in f:
                term = c.copy()
                for _ in range(ex):
                    term = term * xe % pr
                for _ in range(ey):
                    term = term * ye % pr
                val = (val + term) % pr
            comps.append(val)
        Wm, Vm = comps[0], comps[2]
        Qv = 37 * (1813 * Wm % pr * Wm % pr - 1036 * Wm % pr * Vm % pr - 3948 * Vm % pr * Vm % pr) % pr
        ok = np.ones(len(V_), bool)
        for j, p in enumerate(primes):
            ok &= sq[p][Qv[:, j]] | I[:, j]
        survivors.extend(V_[ok].tolist())
    law = GammaLaw((-2, -895104, 25))
    gimg = [primitive(gam) for _, _, gam in images]
    assert all(gamma_form(g_) == 0 for g_ in gimg)
    hits = []
    for v in survivors:
        R = law.O
        for g_, n in zip(gimg, v):
            if n:
                R = law.add(R, law.mul(g_, n))
        W, Zc, Vv = R
        ts = lift_t(W, Vv)
        hits.append({"vec": v, "w": str(Fraction(W, Vv)) if Vv else "oo", "lifts": [str(t) for t in ts]})
        if ts:
            print(json.dumps({"ALERT": "lift to the mu=3/4 fiber", "vec": v, "t": [str(t) for t in ts]}),
                  file=sys.stderr, flush=True)
    print(json.dumps({"box": B, "points": int(len(vecs)), "primes": L, "survivors": len(survivors),
                      "hits": hits[:20], "seconds": round(time.time() - t0, 1)}), flush=True)


if __name__ == "__main__":
    main()
