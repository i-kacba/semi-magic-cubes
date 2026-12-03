#!/usr/bin/env python3
"""Picard number of the row-curve K3 surface of the corner fiber mu = 3/4 (computational).

On the fiber mu = 3/4 (WitnessTripleContact.lean: aF, bF, cF, dF) the row curve is
E: Y^3 - X^3 = D(t) Z^3 over Q(t), D = cF^3 - aF^3 of degree 6 with six simple roots.  Its minimal model S
is an elliptic K3 surface with six fibers of type IV (three lines Y = zeta^k X) and smooth fiber at
infinity.  Shioda-Tate: rho(S) = 2 + 6*2 + rank E(Qbar(t)) = 14 + r, and r >= 4 because of
M0 = (aF, cF), M1 = (dF, bF) and their images under the order-3 automorphism Z -> zeta Z.

For a prime p = 1 (mod 3) of good reduction the script counts #S(F_q), q = p, p^2, takes
Tr(Frob_q | H^2) = #S(F_q) - 1 - q^2, subtracts the 18 known algebraic classes (O and the fiber: 2q; the
two non-identity components of every type IV fiber over F_q: 2q each; the four sections: 4q), and
forms the characteristic polynomial of Frobenius on the remaining 4-dimensional part,
x^4 - e1 x^3 + e2 x^2 - p^2 e1 x + p^4 (e2 = (e1^2 - Tr2)/2; the sign of the constant term is + because
the order-3 automorphism makes this part a Z[zeta]-module).  If this polynomial has no root
p * (root of unity), then rho(S_Fpbar) = 18: the cycle class map embeds NS (x) Q_l Frobenius-equivariantly
in H^2 and a power of Frobenius fixes NS, so this upper bound is unconditional (the Tate conjecture, the
reverse inequality, is not used).  Since rho(S_Qbar) <= rho(S_Fpbar), one such prime gives rho(S_Qbar) = 18,
hence rank E(Qbar(t)) = 4 and rank E(Q(t)) = 2 (the Galois-invariant part of the Q(zeta)-span of M0, M1).
The printed rho_Fpbar for primes with such roots is an informal count, not used for any conclusion.

This is computational exploration: it relies on the Shioda-Tate formula, the specialization of
Neron-Severi groups, the Frobenius-equivariant cycle class map and the correctness of the point count,
none of which is in Lean.

--scan H repeats the computation on every corner fiber of mu-height <= H: the first good prime of
--primes with rho(S_Fpbar) = 18 closes the fiber; fibers with rho > 18 at all good primes tried (at
least --need) are candidates for a third section of the row curve over Q(t).

--specialize t0 ... is a consistency check on mu = 3/4: 2-descent rank bounds of the specialized curves.
A bound at t0 bounds rank E(Q(t)) only if specialization is injective at t0, which is not certified, so
this proves nothing about the generic rank.

Run:  /tmp/wss-venv/bin/python -B witness_search_row_k3.py --primes 7 13 19 31 37 43 61 67
      /tmp/wss-venv/bin/python -B witness_search_row_k3.py --scan 8 --primes 31 43 61 67 73 79 97 103 109 127 139 151 --need 8
      /tmp/wss-venv/bin/python -B witness_search_row_k3.py --specialize 1 2 1/2 3 -1 1/3
"""

import argparse
import json
from fractions import Fraction

import numpy as np

import cypari2

pari = cypari2.Pari()

AF = [Fraction(-37, 4), Fraction(59, 2), Fraction(-37, 4)]          # aF = -37/4 + 59/2 t - 37/4 t^2
CF = [Fraction(-555, 64), Fraction(1197, 32), Fraction(1221, 64)]   # cF


def poly_mul(f, g):
    out = [Fraction(0)] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i + j] += x * y
    return out


def D_coeffs():
    a3 = poly_mul(poly_mul(AF, AF), AF)
    c3 = poly_mul(poly_mul(CF, CF), CF)
    return [c - a for c, a in zip(c3, a3)]


def mod_p(coeffs, p):
    return [x.numerator * pow(x.denominator, -1, p) % p for x in coeffs]


def count_fp(D, p):
    """#S(F_p): smooth fibers Y^3 - X^3 = c, type IV fibers (3p + 1 points), fiber at infinity."""
    x = np.arange(p, dtype=np.int64)
    cubes = x ** 3 % p
    cc = np.bincount(cubes, minlength=p)
    total, roots = 0, 0
    for t in range(p):
        c = 0
        for coef in reversed(D):
            c = (c * t + coef) % p
        if c == 0:
            total += 3 * p + 1
            roots += 1
        else:
            total += int(cc[(cubes + c) % p].sum()) + 3
    c = D[-1]
    total += int(cc[(cubes + c) % p].sum()) + 3
    return total, roots


def count_fp2(D, p):
    """#S(F_{p^2}) with F_{p^2} = F_p[s]/(s^2 - n)."""
    n = next(r for r in range(2, p) if pow(r, (p - 1) // 2, p) == p - 1)
    U, V = np.meshgrid(np.arange(p, dtype=np.int64), np.arange(p, dtype=np.int64), indexing="ij")
    U, V = U.ravel(), V.ravel()
    q = p * p
    cu = (U ** 3 + 3 * U * V * V % p * n) % p
    cv = (3 * U * U % p * V + V ** 3 % p * n) % p
    idx = cu + p * cv
    cc = np.bincount(idx, minlength=q)
    # D(t) for every t = (U, V)
    ru, rv = np.zeros(q, dtype=np.int64), np.zeros(q, dtype=np.int64)
    for coef in reversed(D):
        ru, rv = (ru * U + rv * V % p * n + coef) % p, (ru * V + rv * U) % p
    total, roots = 0, 0
    for k in range(q):
        a_, b_ = int(ru[k]), int(rv[k])
        if a_ == 0 and b_ == 0:
            total += 3 * q + 1
            roots += 1
        else:
            total += int(cc[(cu + a_) % p + p * ((cv + b_) % p)].sum()) + 3
    a_ = D[-1]
    total += int(cc[(cu + a_) % p + p * cv].sum()) + 3
    return total, roots


def fiber_D(mu):
    """D = c^3 - a^3 (rational coefficients, increasing degree) on the corner fiber mu."""
    import witness_search_triple_contact as tc
    tpari = pari("t")
    fam = tc.conic_family("C", pari(mu.numerator) / mu.denominator)
    if fam is None:
        return []
    a, b, c, d = fam
    Dp = pari.simplify(c ** 3 - a ** 3)
    return [Fraction(str(pari.polcoef(Dp, i, "t"))) for i in range(int(pari.poldegree(Dp, "t")) + 1)]


def analyse(p, Dq=None):
    D = mod_p(Dq if Dq is not None else D_coeffs(), p)
    if D[-1] % p == 0:
        return {"p": p, "bad_reduction": "leading coefficient of D vanishes"}
    Dp = pari.Pol([pari.Mod(c, p) for c in reversed(D)], "t")
    if pari.poldegree(pari.gcd(Dp, pari.deriv(Dp, "t")), "t") > 0:
        return {"p": p, "bad_reduction": "D has a repeated root"}
    S1, r1 = count_fp(D, p)
    S2, r2 = count_fp2(D, p)
    q2 = p * p
    tr1, tr2 = S1 - 1 - p * p, S2 - 1 - q2 * q2
    s1 = tr1 - (2 * p + 2 * p * r1 + 4 * p)
    s2 = tr2 - (2 * q2 + 2 * q2 * r2 + 4 * q2)
    assert (s1 * s1 - s2) % 2 == 0
    e1, e2 = s1, (s1 * s1 - s2) // 2
    x = pari("x")
    P = x ** 4 - e1 * x ** 3 + e2 * x ** 2 - p * p * e1 * x + p ** 4
    cyclo = [m for m in (1, 2, 3, 4, 5, 6, 8, 10, 12)
             if pari.poldegree(pari.gcd(P, pari.subst(pari.polcyclo(m, "y"), "y", x / p) * p ** int(pari.eulerphi(m))), "x") > 0]
    roots_ok = all(abs(abs(complex(r)) - p) < 1e-6 * p for r in pari.polroots(P))
    return {"p": p, "S(F_p)": S1, "S(F_p^2)": S2, "roots_of_D_in_Fp": r1, "roots_in_Fp2": r2,
            "trace_H2_p": tr1, "trace_H2_p2": tr2, "e1": e1, "e2": e2, "charpoly_T": str(P),
            "weil_ok": roots_ok, "cyclotomic_factors": cyclo, "rho_Fpbar": 18 + 2 * len(cyclo) if cyclo else 18}


def scan(mu_height, primes, need):
    """For every corner fiber of mu-height <= mu_height: the first good prime with rho(S_Fpbar) = 18
    closes the fiber (rho(S_Qbar) = 18, rank E(Q(t)) = 2); a fiber with rho = 20 at every one of the
    good primes tried (at least `need` of them) is a candidate for a third section over Q(t)."""
    import witness_search_triple_contact_sieve as ts
    for mu in ts.mus(mu_height):
        Dq = fiber_D(mu)
        if len(Dq) != 7:
            continue
        rec = {"mu": str(mu), "rho": {}, "closed_by": None}
        for p in primes:
            if any(x.denominator % p == 0 for x in Dq):
                continue
            r = analyse(p, Dq)
            if "bad_reduction" in r:
                continue
            rec["rho"][p] = r["rho_Fpbar"]
            if r["rho_Fpbar"] == 18:
                rec["closed_by"] = p
                break
        rec["candidate"] = rec["closed_by"] is None and len(rec["rho"]) >= need
        print(json.dumps(rec), flush=True)


def specialize(t_values):
    """Consistency check on mu = 3/4: rank bounds (ellrank, 2-descent) of the specialized curve
    y^2 = x^3 - 432 D(t0)^2 (sixth powers removed).  Silverman's theorem makes E(Q(t)) -> E_t0(Q) injective
    outside an unknown finite set of t0, so a bound at a given t0 is not a bound on the generic rank."""
    pari.allocatemem(2 * 10 ** 9)
    for t0 in t_values:
        val = lambda f: sum(c * t0 ** i for i, c in enumerate(f))
        D = val(CF) ** 3 - val(AF) ** 3
        k0 = -432 * D.numerator ** 2 * D.denominator ** 4
        fa = pari.factor(abs(k0))
        k = 1 if k0 > 0 else -1
        for i in range(int(pari.matsize(fa)[0])):
            k *= int(fa[i, 0]) ** (int(fa[i, 1]) % 6)
        r = pari.ellrank(pari.ellinit([0, 0, 0, 0, k]))
        print(json.dumps({"t0": str(t0), "k_digits": len(str(abs(k))), "rank_lower": int(r[0]),
                          "rank_upper": int(r[1])}), flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--primes", nargs="+", type=int, default=[7, 13, 19, 31])
    ap.add_argument("--scan", type=int, default=0, help="scan corner fibers of this mu-height")
    ap.add_argument("--need", type=int, default=2)
    ap.add_argument("--specialize", nargs="+", help="t0 values: rank bounds of the specialized row curve")
    args = ap.parse_args()
    if args.specialize:
        specialize([Fraction(x) for x in args.specialize])
        return
    if args.scan:
        scan(args.scan, args.primes, args.need)
        return
    for p in args.primes:
        assert p % 3 == 1
        print(json.dumps(analyse(p)), flush=True)


if __name__ == "__main__":
    main()
