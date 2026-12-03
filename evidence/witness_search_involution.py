#!/usr/bin/env python3
"""The involution of the genus-4 ellipse fibers, and what it is.

For each fiber y^3 = F(t) of witness_search_triple_contact_sieve.py (mu, sign choice) the script

  1. looks for a rational Moebius involution sigma(t) = (a t + b)/(c t - a) that permutes the six
     roots of F in pairs (for each of the 15 pairings, the three conditions c r r' - a (r + r') - b = 0
     are solved numerically at 1200 bits and the solution is recognised as rational);
  2. checks exactly that F(sigma t) (c t - a)^6 = (a^2 + b c)^3 F(t);
  3. identifies sigma as a grid symmetry: at three rational t it finds the scale lam and the signed
     cell permutation with grid(sigma t) = lam * (signed permutation of grid(t)).  For the sign
     choices row = col it is the transposition c <-> d (WitnessTripleContact.lean: fiber_transpose,
     tau_transpose_grid); for row = -col it is the transposition composed with the swap of the first
     two rows and columns and the sign -1.

Run:  /tmp/wss-venv/bin/python -B witness_search_involution.py 3/4 4/3 7/9 9/7 3 7
"""

import json
import sys
from fractions import Fraction

import witness_search_triple_contact_sieve as ts

pari = ts.pari
NAMES = ["a", "c", "s", "d", "b", "s2", "u", "u2"]   # grid [[a, c, s], [d, b, s2], [u, u2, z]]


def pairings(idx):
    if not idx:
        yield []
        return
    for j in range(1, len(idx)):
        for rest in pairings(idx[1:j] + idx[j + 1:]):
            yield [(idx[0], idx[j])] + rest


def find_involutions(fc):
    f = sum(pari(c) * pari("t") ** i for i, c in enumerate(fc))
    roots = list(pari.polroots(f, precision=1200))
    found = []
    for P in pairings(list(range(6))):
        rows = [[roots[i] * roots[j], -(roots[i] + roots[j]), -1] for i, j in P]
        r0, r1, r2 = rows
        v = [r0[1] * r1[2] - r0[2] * r1[1], r0[2] * r1[0] - r0[0] * r1[2], r0[0] * r1[1] - r0[1] * r1[0]]
        scale = max(abs(x) for x in v) * max(1, max(abs(x) for x in r2))
        if abs(sum(x * y for x, y in zip(v, r2))) / scale > pari("1e-150"):
            continue
        piv = max(range(3), key=lambda i: abs(v[i]))
        rat = []
        for x in v:
            x = x / v[piv]
            cf = pari.bestappr(pari.real(x), 10 ** 80)
            if abs(pari.imag(x)) > pari("1e-200") or abs(pari.real(x) - cf) > pari("1e-200"):
                break
            rat.append(Fraction(int(pari.numerator(cf)), int(pari.denominator(cf))))
        if len(rat) == 3:
            found.append(rat)  # (c, a, b) up to scale
    return found


def ev(f, t):
    x = pari.subst(f, "t", pari(t.numerator) / t.denominator)
    return Fraction(int(pari.numerator(x)), int(pari.denominator(x)))


def main():
    mus = sys.argv[1:] or ["3/4"]
    for mu in mus:
        for row, col in ts.SIGNS:
            fib = ts.fiber(Fraction(mu), row, col)
            if fib is None:
                continue
            invs = find_involutions(fib["F"])
            rec = {"mu": mu, "row": row, "col": col, "involutions": [[str(x) for x in v] for v in invs]}
            for c, a, b in invs:
                kappa = a * a + b * c
                F = fib["F"]
                # exact functional equation, as polynomials in t
                fpol = sum(pari(x) * pari("t") ** i for i, x in enumerate(F))
                sig = (pari(a.numerator) / a.denominator * pari("t") + pari(b.numerator) / b.denominator) / \
                      (pari(c.numerator) / c.denominator * pari("t") - pari(a.numerator) / a.denominator)
                lhs = pari.subst(fpol, "t", sig) * (pari(c.numerator) / c.denominator * pari("t")
                                                    - pari(a.numerator) / a.denominator) ** 6
                rec["functional_equation"] = bool(pari.simplify(lhs - (pari(kappa.numerator) / kappa.denominator) ** 3 * fpol) == 0)
                # which grid symmetry: at three rational t find the signed cell permutation and the
                # scale lam with grid(sigma t) = lam * (signed permutation of grid(t))
                maps = set()
                for t in (Fraction(1), Fraction(2), Fraction(-1, 3)):
                    if c * t - a == 0:
                        continue
                    s_t = (a * t + b) / (c * t - a)
                    g1 = [ev(f, t) for f in fib["cells"]]      # a, c, s, d, b, s2, u, u2
                    g2 = [ev(f, s_t) for f in fib["cells"]]
                    found = None
                    for j0 in range(8):
                        L = abs(g2[0] / g1[j0])
                        m = []
                        for i in range(8):
                            hit = [("+" if g2[i] == L * g1[j] else "-") + NAMES[j] for j in range(8)
                                   if abs(g2[i]) == L * abs(g1[j])]
                            if len(hit) != 1:
                                break
                            m.append(NAMES[i] + "->" + hit[0])
                        if len(m) == 8:
                            zsign = ev(fib["N"], s_t) / (L ** 3 * ev(fib["N"], t))
                            if zsign in (1, -1):
                                found = " ".join(m) + (" z->+z" if zsign == 1 else " z->-z")
                                break
                    maps.add(found)
                rec["grid_symmetry"] = sorted(str(x) for x in maps)
            print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
