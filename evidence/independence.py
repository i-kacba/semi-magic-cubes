"""Lower bound for rank E_+(K_j) (= rank J(H_j)(Q) since rank E_+(Q) = 0 for j = 1, 2).

The two known points of the genus-10 curve give points P_A, P_B on
H_j: h^2 = v^6 + A v^3 + B^2, and phi(P_A), phi(P_B) in E_+(K_j), K_j = Q(B^(1/3)),
where E_+: y^2 = x^3 + (3x - s)^2, s = A/B - 2, and
    U = v/tau + tau/v,  W = h (v + tau) / (tau^2 v^2),  z = 1/(U + 2),
    (x, y) = (s z, s W z^2).
E_+(K_j) has no 2-torsion (the 2-division cubic has no root in K_j), so if the
images of phi(P_A), phi(P_B) in prod E(F_q)/2E(F_q) over degree-one primes q of
K_j are F_2-independent, the points are Z-independent.  E(F_q)/2 is read off with
the 2-descent map x - e_i (Legendre symbols) at primes where the cubic splits.

    python3 -B independence.py           # independence test
    python3 -B independence.py --exact   # exact coordinates of phi(P_A), phi(P_B) on E_+ of H1
"""

from fractions import Fraction

from zeta_descent import P, Q

POINTS = ((24, 55, 206, 1), (115, 178, 619, 3))


def legendre(a, ell):
    a %= ell
    return 0 if a == 0 else (0 if pow(a, (ell - 1) // 2, ell) == 1 else 1)


def roots_mod(coeffs, ell):
    """Roots in F_ell of sum c_i x^i (brute force, ell small)."""
    return [x for x in range(ell) if sum(c * pow(x, i, ell) for i, c in enumerate(coeffs)) % ell == 0]


def md(r, ell):
    r = Fraction(r)
    return r.numerator * pow(r.denominator, -1, ell) % ell


def h_points(j, p=P, q=Q):
    out = []
    for X, Y, Z, W in POINTS:
        x = Fraction(X, W) ** 3
        if j == 1:
            v, h, A, B = Fraction(X * Y, Z * W), None, 4 * q - 2 * p, p
            h = 2 * x + p - v**3
        elif j == 2:
            v, A, B = Fraction(X * Z, Y * W), 4 * p - 2 * q, q
            h = 2 * x + q - v**3
        else:
            v, A, B = Fraction(Y * Z, X * W), -2 * (p + q), q - p
            h = 2 * x + p + q - v**3
        assert h * h == v**6 + A * v**3 + B * B
        out.append((v, h))
    return out, A, B


def image_mod(v, h, A, B, tau, ell):
    """phi(P) on E_+ mod ell for the degree-one prime tau = tau_ell, as (x, y), or None."""
    s = md(Fraction(A, B) - 2, ell)
    vv, hh = md(v, ell), md(h, ell)
    if vv == 0 or tau == 0:
        return None
    U = (vv * pow(tau, -1, ell) + tau * pow(vv, -1, ell)) % ell
    Wt = hh * (vv + tau) * pow(tau * tau * vv * vv, -1, ell) % ell
    if (U + 2) % ell == 0:
        return None
    z = pow(U + 2, -1, ell)
    x, y = s * z % ell, s * Wt * z * z % ell
    assert (y * y - x**3 - (3 * x - s) ** 2) % ell == 0
    return x, y, s


def no_two_torsion(A, B):
    """E_+(K)[2] = 0: the 2-division cubic x^3 + 9x^2 - 6sx + s^2 has no root mod
    some prime (so it is irreducible over Q), and its discriminant
    -27 s^3 (4 + s) is not -3 times a square, so its root field is not the pure
    cubic field K (discriminant -3 times a square)."""
    s = Fraction(A, B) - 2
    ell = next(l for l in (5, 11, 17, 23, 29, 41, 47, 53) if s.denominator % l
               and not roots_mod([md(s * s, l), md(-6 * s, l), 9, 1], l))
    d = -27 * s**3 * (4 + s) / -3
    n = d.numerator * d.denominator
    assert n < 0 or int(n**0.5) ** 2 != n
    return ell


def main():
    bad = {2, 3, 7, 13, 19, 31, 37, 61, 151, 631}
    for j in (1, 2, 3):
        pts, A, B = h_points(j)
        print(f"H{j}: 2-division cubic of E_+ has no root mod {no_two_torsion(A, B)}; "
              "its root field is not K")
        rows = []  # F_2 vectors: one coordinate pair per prime
        used = 0
        for ell in range(5, 3000):
            if ell in bad or any(ell % d == 0 for d in range(2, int(ell**0.5) + 1)):
                continue
            if any(Fraction(t).denominator % ell == 0 for v, h in pts for t in (v, h)):
                continue
            s = md(Fraction(A, B) - 2, ell)
            es = roots_mod([s * s % ell, -6 * s % ell, 9, 1], ell)
            if len(es) != 3:
                continue
            for tau in roots_mod([(-B) % ell, 0, 0, 1], ell):
                imgs = []
                for v, h in pts:
                    r = image_mod(v, h, A, B, tau, ell)
                    if r is None:
                        break
                    x = r[0]
                    vec = []
                    for i in range(2):
                        e = es[i]
                        if x == e:
                            o = [f for f in es if f != e]
                            vec.append(legendre((e - o[0]) * (e - o[1]), ell))
                        else:
                            vec.append(legendre(x - e, ell))
                    imgs.append(vec)
                else:
                    rows.append(imgs)
                    used += 1
            if used >= 40:
                break
        va = [c for r in rows for c in r[0]]
        vb = [c for r in rows for c in r[1]]
        nza = any(va)
        indep = nza and any(vb) and va != vb
        print(f"H{j}: {used} degree-one primes; image of phi(P_A) nonzero: {nza}; "
              f"phi(P_A), phi(P_B) independent mod 2: {indep}")


def exact_points_h1(p=P, q=Q):
    """phi(P_A), phi(P_B) in E_+(Q(tau)), tau^3 = p, as coefficient lists of 1, tau, tau^2."""

    def km(a, b):
        r = [Fraction(0)] * 5
        for i in range(3):
            for j in range(3):
                r[i + j] += a[i] * b[j]
        return [r[0] + p * r[3], r[1] + p * r[4], r[2]]

    def ka(a, b):
        return [x + y for x, y in zip(a, b)]

    def kinv(a):
        # a^-1 = conj-free formula via solving the 3x3 multiplication matrix
        M = [km(a, [Fraction(int(i == j)) for i in range(3)]) for j in range(3)]  # columns
        A = [[M[j][i] for j in range(3)] + [Fraction(int(i == 0))] for i in range(3)]
        for c in range(3):
            r = next(i for i in range(c, 3) if A[i][c] != 0)
            A[c], A[r] = A[r], A[c]
            A[c] = [x / A[c][c] for x in A[c]]
            for i in range(3):
                if i != c:
                    A[i] = [x - A[i][c] * y for x, y in zip(A[i], A[c])]
        return [A[i][3] for i in range(3)]

    def kc(x):
        return [Fraction(x), Fraction(0), Fraction(0)]

    tau, s = [Fraction(0), Fraction(1), Fraction(0)], Fraction(4 * (q - p), p)
    (pts, A, B) = h_points(1)
    out = []
    for v, h in pts:
        v, h = kc(v), kc(h)
        U = ka(km(v, kinv(tau)), km(tau, kinv(v)))
        W = km(km(h, ka(v, tau)), kinv(km(km(tau, tau), km(v, v))))
        z = kinv(ka(U, kc(2)))
        x, y = km(kc(s), z), km(km(kc(s), W), km(z, z))
        line = ka(km(kc(3), x), kc(-s))
        assert km(y, y) == ka(km(x, km(x, x)), km(line, line))
        out.append((x, y))
    return out


if __name__ == "__main__":
    import sys

    if "--exact" in sys.argv:
        for name, (x, y) in zip("AB", exact_points_h1()):
            print(f"G_{name}: x = {x[0]} + ({x[1]})*tau + ({x[2]})*tau^2")
            print(f"     y = {y[0]} + ({y[1]})*tau + ({y[2]})*tau^2")
    else:
        main()
