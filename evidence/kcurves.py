"""Bounded experiment: diagonal cubics over k = Q(zeta_3) attached to a descent branch.

For a point (X:Y:Z:W) of C10 put L1 = Y - zeta^i X, L2 = Z - zeta^j X, L3 = Z - zeta^k Y with
i = j - k (mod 3), so that L2 - L3 = zeta^k L1.  Writing L_r = c_r * cube (c_r in k^*/k^*3, the
descent classes of the branch) gives a point on the diagonal cubic over k
    c2 B^3 - c3 C^3 - zeta^k c1 A^3 = 0,
whose Jacobian is x^3 + y^3 = m, m = zeta^k c1 c2 c3.  If its Mordell-Weil rank over k is 0,
every point of C10(Q) with the same classes (c1, c2, c3) maps to the finite group E(k)
(a torsion coset), which finishes that refinement by a finite check.  (i, j, k) = (0, 0, 0) is
the rational diagonal cubic of the coefficient sieve, base-changed to k.

The rank bound is rank_{Z[zeta]} E(k) <= dim Sel^(1-zeta)(E/k) - 1, computed with the same
(1 - zeta)-descent as zeta_descent.py but with branch points in k.  Lower bound: the class
3 P0 - H (P0 = (1:1:1), H the line class) lies in Jac(k), and the tangent map P -> third point
is multiplication by -2 on P - O (O a flex).  If 3 P0 - H were torsion, P0 - O would be torsion,
and torsion injects into the reduction at every degree-one prime q not dividing 3 * coefficients,
so the return time of P0 under the tangent map would be the same modulo every such q.  Two
different return times therefore prove rank_{Z[zeta]} E(k) >= 1.

    python3 -B kcurves.py
"""

import random

from zeta_descent import (LAM, ZETA, InertPlace, LambdaPlace, SplitPlace, econj, ediv, emul,
                          enorm, epow, esub, factor_int, kernel, rank, split_prime, vadd,
                          vscale)

POINTS = {"A": (24, 55, 206), "B": (115, 178, 619)}


def cube_free(m):
    """Cube-free representative of m in Z[zeta] (up to units +-1)."""
    out = (1, 0)
    for ell in factor_int(enorm(m)):
        if ell == 3:
            primes = [LAM]
        elif ell % 3 == 1:
            pi = split_prime(ell)
            primes = [pi, econj(pi)]
        else:
            primes = [(ell, 0)]
        for pr in primes:
            v = 0
            while (y := ediv(m, pr)) is not None:
                m, v = y, v + 1
            out = emul(out, epow(pr, v % 3))
    # m is now a unit +-zeta^e; keep zeta^e
    for e in range(3):
        for sgn in (1, -1):
            if m == (sgn * epow(ZETA, e)[0], sgn * epow(ZETA, e)[1]):
                return emul(out, epow(ZETA, e))
    raise ValueError(m)


class KCurve:
    """v^3 = u (u - m), m in Z[zeta]; branched at 0, m, infinity."""

    def __init__(self, m):
        self.a, self.e, self.n = [(0, 0), m], [1, 1], 2

    def torsion_class(self, place):
        # delta(P_0 - P_inf): coordinate of u - 0 equals (0 - m)^-1 mod cubes
        c = place.cls(esub((0, 0), self.a[1]))
        return vscale(-1, c)

    def point_class(self, place, num, den):
        cl = []
        for a in self.a:
            top = esub(num, emul(a, den))
            if top == (0, 0):
                return None
            t, d = place.cls(top), place.cls(den)
            cl.append(tuple((s - r) % 3 for s, r in zip(t, d)))
        if any(vadd(*cl)):
            return None
        return cl[0]


def places_for(m):
    primes = set(factor_int(enorm(m))) - {3}
    pl, gens = [LambdaPlace()], [ZETA, LAM]
    for ell in sorted(primes):
        if ell % 3 == 1:
            pi = split_prime(ell)
            pl += [SplitPlace(pi, ell), SplitPlace(econj(pi), ell)]
            gens += [pi, econj(pi)]
        else:
            pl.append(InertPlace(ell))
            gens.append((ell, 0))
    return pl, gens


def local_image(curve, place, rng, want, tries=60000):
    vecs = [curve.torsion_class(place)]
    if rank(vecs, place.dim) == want:
        return vecs
    ell = getattr(place, "ell", 3)
    uni = getattr(place, "pi", LAM if ell == 3 else (ell, 0))
    for _ in range(tries):
        j = rng.randint(-6, 8)
        u = (rng.randint(-ell**3, ell**3), rng.randint(-ell**3, ell**3))
        if isinstance(place, SplitPlace):
            u = (u[0], 0)
        if u == (0, 0):
            continue
        num, den = (emul(u, epow(uni, j)), (1, 0)) if j >= 0 else (u, epow(uni, -j))
        if rng.random() < 0.5:  # near the branch point m
            num = (num[0] + emul(curve.a[1], den)[0], num[1] + emul(curve.a[1], den)[1])
        c = curve.point_class(place, num, den)
        if c is not None and rank(vecs + [c], place.dim) > rank(vecs, place.dim):
            vecs.append(c)
            if rank(vecs, place.dim) == want:
                return vecs
    raise RuntimeError(f"local image at {place.name} incomplete")


def selmer_dim(m, seed=1):
    curve, rng = KCurve(m), random.Random(seed)
    places, gens = places_for(m)
    eqs = []
    for pl in places:
        want = 1 + (1 if isinstance(pl, LambdaPlace) else 0)
        img = local_image(curve, pl, rng, want)
        cols = [pl.cls(g) for g in gens]
        for y in kernel(img, pl.dim):
            eqs.append([sum(y[r] * c[r] for r in range(pl.dim)) % 3 for c in cols])
    return len(kernel(eqs, len(gens)))


def forms(X, Y, Z, i, j, k):
    z = [epow(ZETA, t) for t in range(3)]
    L1 = esub((Y, 0), emul(z[i], (X, 0)))
    L2 = esub((Z, 0), emul(z[j], (X, 0)))
    L3 = esub((Z, 0), emul(z[k], (Y, 0)))
    assert esub(L2, L3) == emul(z[k], L1)
    return L1, L2, L3


def egcd(a, b):
    while b != (0, 0):
        n = enorm(b)
        num = emul(a, econj(b))
        q = ((2 * num[0] + n) // (2 * n), (2 * num[1] + n) // (2 * n))
        a, b = b, esub(a, emul(q, b))
    return a


def tangent_heights(a, b, c, steps=5):
    """log2-heights of the tangent iterates of (1:1:1) on a A^3 + b B^3 + c C^3 = 0."""
    def cube(x):
        return emul(x, emul(x, x))

    P, out = ((1, 0), (1, 0), (1, 0)), []
    for _ in range(steps):
        x, y, z = P
        ax, by, cz = emul(a, cube(x)), emul(b, cube(y)), emul(c, cube(z))
        P = (emul(x, esub(by, cz)), emul(y, esub(cz, ax)), emul(z, esub(ax, by)))
        g = egcd(egcd(P[0], P[1]), P[2])
        P = tuple(ediv(t, g) for t in P)
        out.append(max(enorm(t) for t in P).bit_length())
    return out


def return_time(a, b, c, ell, z, limit=100000):
    """First m > 0 with T^m(P0) = P0 for the tangent map T on the cubic mod ell (zeta -> z),
    or None if P0 is not periodic within the limit."""
    red = [(t[0] + t[1] * z) % ell for t in (a, b, c)]

    def norm(P):
        for t in P:
            if t % ell:
                inv = pow(t, -1, ell)
                return tuple(u * inv % ell for u in P)
        return None

    P0 = norm((1, 1, 1))
    P, seen = P0, {}
    for m in range(1, limit):
        x, y, w = P
        ax, by, cw = red[0] * x**3 % ell, red[1] * y**3 % ell, red[2] * w**3 % ell
        P = norm((x * (by - cw), y * (cw - ax), w * (ax - by)))
        if P is None:  # P was a flex: T(P) = P
            return None
        if P == P0:
            return m
        if P in seen:
            return None
        seen[P] = m
    return None


def nontorsion_witness(a, b, c, bad):
    """Two degree-one primes with different return times (proves 3 P0 - H non-torsion)."""
    times = {}
    for ell in range(7, 2000):
        if ell % 3 != 1 or ell in bad or any(ell % d == 0 for d in range(2, int(ell**0.5) + 1)):
            continue
        pi = split_prime(ell)
        for pr in (pi, econj(pi)):
            z = (-pr[0] * pow(pr[1], -1, ell)) % ell
            if any((t[0] + t[1] * z) % ell == 0 for t in (a, b, c)):
                continue
            rt = return_time(a, b, c, ell, z)
            times[(ell, pr)] = rt
            vals = set(times.values())
            if len(vals) > 1:
                return times
    return None


def main():
    for name, (X, Y, Z) in POINTS.items():
        print(f"known point {name} = ({X}:{Y}:{Z})")
        for j in range(3):
            for k in range(3):
                i = (j - k) % 3
                L1, L2, L3 = forms(X, Y, Z, i, j, k)
                m = cube_free(emul(epow(ZETA, k), emul(L1, emul(L2, L3))))
                d = selmer_dim(m)
                a = emul(epow(ZETA, k), L1)
                coeffs = ((-a[0], -a[1]), L2, (-L3[0], -L3[1]))
                bad = set(factor_int(enorm(emul(a, emul(L2, L3)))))
                wit = nontorsion_witness(*coeffs, bad)
                lo = 1 if wit else 0
                shown = sorted(wit.items())[-2:] if wit else None
                print(f"  (i,j,k)=({i},{j},{k}): N(m) = {factor_int(enorm(m))}, dim Sel = {d}, "
                      f"{lo} <= rank_Z[zeta] E(k) <= {d - 1}; return times {shown}")


if __name__ == "__main__":
    main()
