"""Exact check of why elliptic Chabauty for H1 via E+ over K1 = Q(152551^(1/3)) cannot
give a finite answer.

Claim: every point phi(R), R in H1(Q) (indeed R in H1(Q_l)), has trace zero:
Tr_{K1/Q} phi(R) = sum over the rho-orbit of R = phi_*(R + rho R + rho^2 R) = 3 phi(P_0) = O,
because the rho-orbits are the fibres of H1 -> H1/rho = P^1 and P_0 (v = 0) is a fixed point
mapping to the 3-torsion point T.  Since rank E+(Q) = 0, E+(K1) (x) Q is also trace-zero, so
the l-adic closure of E+(K1) is (up to torsion) an open subgroup of the 2-dimensional trace-zero
group A+(Q_l) ~ J(H1)(Q_l), which contains the whole curve phi(H1(Q_l)): Chabauty returns
infinitely many l-adic candidates near each known point.  This is rank J(H1)(Q) = 2 = genus in
disguise.

The exact check below: a point G in E(K1) with x(G) not rational has trace O iff its three
conjugates are collinear, i.e. iff y(G) = lam*x(G) + mu with lam, mu in Q.  It is verified
for the generators G_A, G_B (and T has trace 3T = O).

    python3 -B chabauty_obstruction.py
"""

from fractions import Fraction

from independence import exact_points_h1


def trace_zero_line(x, y):
    """(lam, mu) with y = lam x + mu over Q, or None.  x, y: coefficients of 1, tau, tau^2."""
    if x[1] == 0 and x[2] == 0:
        return None
    lam = y[1] / x[1] if x[1] else y[2] / x[2]
    if y[1] != lam * x[1] or y[2] != lam * x[2]:
        return None
    return lam, y[0] - lam * x[0]


def main():
    s = Fraction(257908, 1147)
    for name, (x, y) in zip("AB", exact_points_h1()):
        line = trace_zero_line(x, y)
        assert line is not None, f"G_{name} is not trace-zero"
        lam, mu = line
        # the line meets y^2 = x^3 + (3x - s)^2 in the three conjugates of G:
        # x^3 + 9x^2 - 6 s x + s^2 - (lam x + mu)^2 must vanish at x(G) (cubic over Q)
        c = [s * s - mu * mu, -6 * s - 2 * lam * mu, 9 - lam * lam, Fraction(1)]
        # evaluate at x(G) in K1 (tau^3 = p)
        p = 152551

        def km(a, b):
            r = [Fraction(0)] * 5
            for i in range(3):
                for j in range(3):
                    r[i + j] += a[i] * b[j]
            return [r[0] + p * r[3], r[1] + p * r[4], r[2]]

        acc, xp = [Fraction(0)] * 3, [Fraction(1), Fraction(0), Fraction(0)]
        for ci in c:
            acc = [u + ci * v for u, v in zip(acc, xp)]
            xp = km(xp, x)
        assert acc == [0, 0, 0]
        print(f"G_{name}: conjugates collinear on y = ({lam}) x + ({mu}); Tr(G_{name}) = O  [exact]")
    print("T = (0, s) has order 3, Tr(T) = 3T = O.")
    print("=> E+(K1) (x) Q = trace-zero part; phi(H1) lies in it; Chabauty via E+ gives N = infinity.")


if __name__ == "__main__":
    main()
