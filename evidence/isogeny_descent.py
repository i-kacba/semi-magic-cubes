"""Rank bounds for the elliptic quotients E_+- of the genus-2 curves H_j by
descent via the rational 3-isogeny (Cohen-Pazuki, Acta Arith. 140 (2009)).

H_j: h^2 = v^6 + A v^3 + B^2 is bielliptic over K_j = Q(B^(1/3)); with
tau^3 = B, U = v/tau + tau/v the quotients are W^2 = (U +- 2)(U^3 - 3U + A/B),
i.e. E_t: y^2 = x^3 + (3x + t)^2 with t = -(A/B - 2) for E_+ and t = A/B + 2
for E_-.  (0, t) is a rational 3-torsion point.

For E: y^2 = x^3 + (ax + b)^2 and Ehat: y^2 = x^3 - 3(ax + bh)^2,
bh = (27b - 4a^3)/9, the maps
    alpha:  E(Q)    -> Q^*/Q^*3,          P -> y - (ax + b)
    alphah: Ehat(Q) -> (Q(zeta)^*/cubes)^-, P -> y - sqrt(-3)(ax + bh)
have kernels phihat(Ehat(Q)) and phi(E(Q)), and
    rank E(Q) <= dim Sel^alpha + dim Sel^alphah - 1.
Local images are found from local points.  At each bad prime they are exact
annihilators under local Tate duality, so their dimensions must add up to
dim H^1(Q_l, mu_3); reaching that sum certifies both images.

    python3 -B isogeny_descent.py            # E_+- for H1, H2, H3
    python3 -B isogeny_descent.py --control  # y^2 = x^3 + (3x + t)^2, small t
"""

import random
import sys
from fractions import Fraction

from zeta_descent import (P, Q, ZETA, LAM, InertPlace, LambdaPlace, econj, ediv, emul,
                          factor_int, kernel, rank, split_prime)

PREC = 40  # l-adic digits for square roots


def vl(r, ell):
    r = Fraction(r)
    if r == 0:
        return 10**9
    n, d, v = r.numerator, r.denominator, 0
    while n % ell == 0:
        n //= ell
        v += 1
    while d % ell == 0:
        d //= ell
        v -= 1
    return v


def unit_mod(r, ell, k):
    """r / ell^v(r) modulo ell^k."""
    r = Fraction(r) / Fraction(ell) ** vl(r, ell)
    m = ell**k
    return r.numerator * pow(r.denominator, -1, m) % m


def sqrt_ladic(r, ell, prec=PREC):
    """An integer-or-fraction s with s^2 = r up to relative precision ell^prec,
    or None if r is not a square in Q_ell (r != 0)."""
    v = vl(r, ell)
    if v % 2:
        return None
    u = unit_mod(r, ell, prec + 3)
    m = ell ** (prec + 3)
    if ell == 2:
        if u % 8 != 1:
            return None
        s = 1
        for k in range(3, prec + 3):  # lift s^2 = u mod 2^(k+1)
            if (s * s - u) % (2 ** (k + 1)):
                s += 2 ** (k - 1)
        s %= m
    else:
        if pow(u, (ell - 1) // 2, ell) != 1:
            return None
        s = next(t for t in range(1, ell) if (t * t - u) % ell == 0)
        for _ in range(prec.bit_length() + 3):  # Newton
            s = (s - (s * s - u) * pow(2 * s, -1, m)) % m
    return Fraction(ell) ** (v // 2) * s


def zeta_ladic(ell, z0, prec=PREC):
    m = ell**prec
    z = z0
    for _ in range(prec.bit_length() + 3):
        z = (z - (z * z + z + 1) * pow(2 * z + 1, -1, m)) % m
    return z


# ------------------------------------------------- classes, l-adic numbers


class RatPlace:
    """Q_l^*/Q_l^*3 for a rational prime l: (v mod 3, unit class)."""

    def __init__(self, ell):
        self.ell = ell
        self.dim = 1 if ell % 3 == 2 else 2
        if ell % 3 == 1:
            self.z = next(t for t in range(2, ell) if (t * t + t + 1) % ell == 0)

    def cls(self, r, err_v=None):
        """Class of the l-adic number r known modulo ell^err_v (None: too imprecise)."""
        ell, v = self.ell, vl(r, self.ell)
        need = 0 if ell % 3 == 2 else (2 if ell == 3 else 1)
        if err_v is not None and v + need + 1 > err_v:
            return None
        if ell % 3 == 2:  # units are cubes
            return (v % 3,)
        if ell == 3:  # units = +-1 mod 9 are cubes; (Z/9)^*/{+-1} = <2>
            return (v % 3, {1: 0, 8: 0, 2: 1, 7: 1, 4: 2, 5: 2}[unit_mod(r, 3, 2)])
        t = pow(unit_mod(r, ell, 1), (ell - 1) // 3, ell)
        return (v % 3, {1: 0, self.z: 1, self.z * self.z % ell: 2}[t])


def _to_int_pair(A, B, ell, err_v):
    """Scale A + B zeta by its common denominator D; return integers (a, b),
    D, and the l-adic precision M of (a, b)."""
    A, B = Fraction(A), Fraction(B)
    D = A.denominator * B.denominator
    M = (err_v if err_v is not None else PREC) + vl(D, ell)
    return (int(A * D), int(B * D)), D, M


class MinusPlace:
    """The minus part of (Q(zeta) (x) Q_l)^*/cubes, i.e. H^1(Q_l, Z/3).
    Split l: the class at the place above l dividing pi (uniformiser l).
    l = 3: the full class in K_lambda^*/cubes (minus elements stay minus).
    Inert l: the unit class in F_(l^2)^*/cubes."""

    def __init__(self, ell):
        self.ell = ell
        if ell % 3 == 1:
            pi = split_prime(ell)
            z0 = (-pi[0] * pow(pi[1], -1, ell)) % ell
            self.Z = zeta_ladic(ell, z0)
            self.rat = RatPlace(ell)
            self.rat.z = z0
            self.dim = 2
        elif ell == 3:
            self.lam = LambdaPlace()
            self.dim = 4
        else:
            self.inert = InertPlace(ell)
            self.dim = 1

    def cls_pair(self, A, B, err_v=None):
        """Class of A + B*zeta, A and B in Q_l known modulo ell^err_v."""
        ell = self.ell
        if ell % 3 == 1:
            err = PREC - 2 + vl(B, ell)
            if err_v is not None:
                err = min(err, err_v)
            return self.rat.cls(Fraction(A) + Fraction(B) * self.Z, err)
        (a, b), D, M = _to_int_pair(A, B, ell, err_v)
        if (a, b) == (0, 0):
            return None
        if ell == 3:
            x, v = (a, b), 0
            while (x[0] + x[1]) % 3 == 0:  # v_lambda; precision is lambda^(2M)
                x, v = ediv(x, LAM), v + 1
                if v + 4 > 2 * M:
                    return None
            full, dcls = self.lam.cls((a, b)), self.lam.cls((D, 0))
            return tuple((s - t) % 3 for s, t in zip(full, dcls))
        v = min(vl(a, ell), vl(b, ell))
        if v + 1 > M:
            return None
        return (self.inert.cls((a, b))[1],)  # D is rational: unit class 0

    def cls_global(self, beta):
        if self.ell % 3 == 1:
            return self.rat.cls(beta[0] + beta[1] * self.Z, PREC - 2)
        if self.ell == 3:
            return self.lam.cls(beta)
        return (self.inert.cls(beta)[1],)


# -------------------------------------------------------------- descent


def bad_primes(a, b):
    disc = 16 * b**3 * (4 * a**3 - 27 * b)
    s = set(factor_int(disc.numerator)) | set(factor_int(disc.denominator)) | {2, 3}
    return sorted(s)


def random_x(rng, ell):
    j = rng.randint(-8, 8)
    u = rng.randint(1, ell**4) * rng.choice((1, -1))
    return Fraction(u) * Fraction(ell) ** j


def local_images(a, b, ell, rng, tries=40000):
    """Local images of alpha (at l, in Q_l^*/cubes) and alphah (minus part)."""
    bh = Fraction(27 * b - 4 * a**3, 9)
    rp, mp = RatPlace(ell), MinusPlace(ell)
    h = 2 if ell % 3 != 2 else 1
    # torsion: alpha(T) = (2b)^2, alpha(-T) = 2b
    img_a = [rp.cls(2 * b)]
    img_h = []
    for t in range(tries):
        if rank(img_a, rp.dim) + rank(img_h, mp.dim) == h:
            return img_a, img_h, t
        x = random_x(rng, ell) + (rng.choice((0, 0, -b / a if a else 0)))
        if t % 2 == 0:
            f = x**3 + (a * x + b) ** 2
            if f == 0:
                continue
            y = sqrt_ladic(f, ell)
            if y is None:
                continue
            err = vl(f, ell) // 2 + PREC - 2
            c = rp.cls(y - (a * x + b), err)
            if c is not None and rank(img_a + [c], rp.dim) > rank(img_a, rp.dim):
                img_a.append(c)
        else:
            g = x**3 - 3 * (a * x + bh) ** 2
            if g == 0:
                continue
            y = sqrt_ladic(g, ell)
            if y is None:
                continue
            err = vl(g, ell) // 2 + PREC - 2
            L = a * x + bh
            c = mp.cls_pair(y - L, -2 * L, err)  # y - (1 + 2 zeta) L
            if c is not None and rank(img_h + [c], mp.dim) > rank(img_h, mp.dim):
                img_h.append(c)
    return img_a, img_h, None


def selmer_bound(a, b, seed=2, verbose=True, label=""):
    a, b = Fraction(a), Fraction(b)
    S = bad_primes(a, b)
    rng = random.Random(seed)
    # global bases
    rat_gens = S[:]  # cube-free rationals supported on S (-1 is a cube)
    minus_gens = [ZETA]
    for ell in S:
        if ell % 3 == 1:
            pi = split_prime(ell)
            minus_gens.append(emul(pi, emul(econj(pi), econj(pi))))  # pi / pibar mod cubes
    eq_a, eq_h, report = [], [], []
    for ell in S:
        img_a, img_h, t = local_images(a, b, ell, rng)
        rp, mp = RatPlace(ell), MinusPlace(ell)
        da, dh = rank(img_a, rp.dim), rank(img_h, mp.dim)
        h = 2 if ell % 3 != 2 else 1
        report.append((ell, da, dh, h, t))
        if da + dh != h:
            raise RuntimeError(f"{label}: local images at {ell} not certified ({da}+{dh} != {h})")
        cols = [rp.cls(Fraction(g)) for g in rat_gens]
        for yv in kernel(img_a, rp.dim):
            eq_a.append([sum(yv[r] * c[r] for r in range(rp.dim)) % 3 for c in cols])
        cols = [mp.cls_global(g) for g in minus_gens]
        for yv in kernel(img_h, mp.dim):
            eq_h.append([sum(yv[r] * c[r] for r in range(mp.dim)) % 3 for c in cols])
    sa = len(kernel(eq_a, len(rat_gens)))
    sh = len(kernel(eq_h, len(minus_gens)))
    if verbose:
        print(f"{label}: S = {S}")
        for ell, da, dh, h, t in report:
            print(f"    l={ell:>4}: dim im(alpha) {da} + dim im(alphah) {dh} = {h} (certified, {t} tries)")
        print(f"    dim Sel^alpha = {sa}, dim Sel^alphah = {sh}, rank E(Q) <= {sa + sh - 1}")
    return sa + sh - 1


def quotient_curves(p=P, q=Q):
    """t-values of E_+ and E_- for H1, H2, H3 (y^2 = x^3 + (3x + t)^2)."""
    out = []
    for name, A, B in (("H1", 4 * q - 2 * p, p), ("H2", 4 * p - 2 * q, q),
                       ("H3", -2 * (p + q), q - p)):
        c = Fraction(A, B)
        out.append((f"{name} E_+", -(c - 2)))
        out.append((f"{name} E_-", c + 2))
    return out


def integral_ab(t):
    """y^2 = x^3 + (3x + t)^2 -> y^2 = x^3 + (3 mu x + t mu^3)^2 with integral coefficients."""
    mu = Fraction(t).denominator
    return 3 * mu, t * mu**3


if __name__ == "__main__":
    if "--control" in sys.argv:
        # a = 0: y^2 = x^3 + k^2 is birational to v^3 = u(u + 2k), whose Jacobian is
        # 3-isogenous to x^3 + y^3 = 2k; compare with the independent (1 - zeta) code
        from zeta_descent import Trigonal, selmer
        for k in (1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 19, 21, 25, 43, 657, 1729):
            d, _, _ = selmer(Trigonal("", [0, 2 * k], [1, 1]), verbose=False)
            print(f"y^2 = x^3 + {k}^2: 3-isogeny bound {selmer_bound(0, k, verbose=False)}, "
                  f"(1 - zeta) bound for x^3 + y^3 = {2 * k}: {d - 1}")
    else:
        for label, t in quotient_curves():
            a, b = integral_ab(t)
            selmer_bound(a, b, label=f"{label}: y^2 = x^3 + (3x + {t})^2")
