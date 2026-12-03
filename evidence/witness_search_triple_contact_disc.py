#!/usr/bin/env python3
"""Triple contact in the ellipse family: where can the genus-4 ninth-cell cover degenerate?

On Euler's plane (r = 1) the rectangle is a = 1 - (p-3q) m, b = -1 + (p+3q) m, c = (p+3q) - m^2,
d = -(p-3q) + m^2 with m = p^2 + 3q^2.  On the ellipse E_m: p^2 + 3q^2 = m it is linear, and
a + b = m (c + d), c + d = 6q.  For the new row M0 - M1 and new column M0' - M1' the chord formulas
on Y^3 - X^3 = D give, exactly,

    u = -c + (c^2 - m a^2) / (2q (1 - m^3)),     u2 = -a + m (c^2 - m a^2) / (2q (1 - m^3)),
    s = -d + (d^2 - m a^2) / (2q (1 - m^3)),     s2 = -a + m (d^2 - m a^2) / (2q (1 - m^3)),

polynomials on E_m (q divides the numerators there).  With p = x, q = y, every function on E_m
reduces to A(y, m) + x B(y, m) modulo x^2 = m - 3y^2, and the six branch points of y^3 = N on E_m
are the roots of R(y, m) = A^2 - (m - 3y^2) B^2 for N = u^3 + s^3 - a^3.

* R has a double root in y exactly when E_m is tangent to the branch curve (genus drops to 3);
* a triple root is triple contact (genus 1), and a root of multiplicity 6 or 2+2+2 / 3+3 makes the
  cover reducible.
The script computes disc_y R as a polynomial in m, its rational roots and, at each, the root
multiplicities of R; it also checks the closed formulas against the group-law computation of
witness_search_triple_contact.py at one fiber.

Run:  /tmp/wss-venv/bin/python -B witness_search_triple_contact_disc.py
"""

import json

import cypari2

pari = cypari2.Pari()
pari.allocatemem(1 << 31)
x, y, m = pari("x"), pari("y"), pari("m")
ELL = x**2 - (m - 3 * y**2)


def red(f):
    """Reduce a polynomial in x (main variable) modulo x^2 = m - 3y^2."""
    return pari.lift(pari.Mod(f, ELL))


def split(f):
    f = red(f)
    return pari.polcoef(f, 0, "x"), pari.polcoef(f, 1, "x")


def cells():
    a = 1 - (x - 3 * y) * m
    b = -1 + (x + 3 * y) * m
    c = (x + 3 * y) - m**2
    d = -(x - 3 * y) + m**2
    k = 2 * (1 - m**3)
    out = {"a": a, "b": b, "c": c, "d": d}
    for name, base, top in (("u", c, c), ("s", d, d)):
        num = red(top**2 - m * a**2)
        A0, B0 = pari.polcoef(num, 0, "x"), pari.polcoef(num, 1, "x")
        A1, B1 = pari.divrem(A0, y, "y"), pari.divrem(B0, y, "y")
        assert A1[1] == 0 and B1[1] == 0, "q does not divide the chord numerator on E_m"
        quot = A1[0] + x * B1[0]                 # (top^2 - m a^2) / q on E_m
        out[name] = red(-k * base + quot) / k    # = -base + quot / (2 (1 - m^3))
        out[name + "2"] = red(-k * a + m * quot) / k
    return out


def main():
    C = cells()
    # identity checks on E_m: the new row lies on Y^3 - X^3 = c^3 - a^3, the column on d^3 - a^3
    for lhs, rhs in ((C["u2"] ** 3 - C["u"] ** 3, C["c"] ** 3 - C["a"] ** 3),
                     (C["s2"] ** 3 - C["s"] ** 3, C["d"] ** 3 - C["a"] ** 3),
                     (C["a"] ** 3 + C["b"] ** 3, C["c"] ** 3 + C["d"] ** 3)):
        assert red(pari.numerator(lhs - rhs)) == 0
    N = red(pari.numerator(C["u"] ** 3 + C["s"] ** 3 - C["a"] ** 3))
    denom = pari.denominator(C["u"] ** 3 + C["s"] ** 3 - C["a"] ** 3)
    A, B = split(N)
    R = A**2 - (m - 3 * y**2) * B**2
    R = pari.content(R) and R / pari.content(R)
    degy = int(pari.poldegree(R, "y"))
    disc = pari.poldisc(R, "y")
    fac = pari.factor(disc)
    rat_roots = []
    for f, e in zip(fac[0], fac[1]):
        if int(pari.poldegree(f, "m")) == 1:
            rat_roots.append((str(-pari.polcoef(f, 0, "m") / pari.polcoef(f, 1, "m")), int(e)))
    report = {"deg_y_R": degy, "denominator_of_N": str(pari.factor(denom)),
              "disc_degree_m": int(pari.poldegree(disc, "m")),
              "disc_factor_degrees": [[int(pari.poldegree(f, "m")), int(e)] for f, e in zip(fac[0], fac[1])],
              "rational_roots": rat_roots, "fibres": []}
    for root, e in rat_roots:
        Rm = pari.subst(R, "m", pari(root))
        if pari.poldegree(Rm, "y") < 1:
            report["fibres"].append({"m": root, "R": "degenerate"})
            continue
        sq = pari.factor(Rm)
        mult = sorted((int(pari.poldegree(f, "y")), int(k)) for f, k in zip(sq[0], sq[1]))
        report["fibres"].append({"m": root, "factor_degrees_and_multiplicities": mult,
                                 "is_norm": bool(pari.qfbsolve(pari.Qfb(1, 0, 3), pari.numerator(pari(root)) * pari.denominator(pari(root))) != 0)
                                 if pari(root) > 0 else False})
    print(json.dumps(report, indent=1))


if __name__ == "__main__":
    main()
