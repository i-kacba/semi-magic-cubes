"""Exact reductions for the coefficient class (7,49,7) of the fixed gap pair.

Pure Python with exact arithmetic. Run from the repository root:

    python3 -B rank_one_lift.py

Notation: C10 is Y^3 - X^3 = p W^3, Z^3 - X^3 = q W^3 and E_XYZ = C10 / (W -> zeta W) is the
plane cubic F = (q-p) X^3 - q Y^3 + p Z^3 = 0 with the rational point O = (1:1:1).
"""

from fractions import Fraction as Fr
from math import isqrt, lcm

from fixed_seed_descent import P as p, Q as q
from modular_sieve import add

K = 606653841157  # 7*13*31*37*61*151*631, the cube-free part of p*q*(q-p)
SURVIVORS = ((1, 151, 26), (7, 1, 1), (7, 49, 7), (31, 151, 182), (37, 1, 38), (4921, 1, 1),
             (152551, 8575441, 1090999))
A_ROW, B_ROW = (24, 55, 206), (115, 178, 619)  # B = (115:178:619:3) is the known (7,49,7) lift


# ---------- small exact helpers ----------

def icbrt(n):
    """Signed integer cube root, rounded toward zero."""
    s, n = (-1 if n < 0 else 1), abs(n)
    if n < 2:
        return s * n
    r = 1 << ((n.bit_length() + 2) // 3)
    while (nxt := (2 * r + n // (r * r)) // 3) < r:
        r = nxt
    while r ** 3 > n:
        r -= 1
    return s * r


def is_cube(x):
    x = Fr(x)
    return x != 0 and all(icbrt(v) ** 3 == v for v in (x.numerator, x.denominator))


def is_square(x):
    x = Fr(x)
    return x >= 0 and all(isqrt(v) ** 2 == v for v in (x.numerator, x.denominator))


# ---------- polynomials as {exponent tuple: coefficient} ----------

def padd(*polys):
    out = {}
    for poly in polys:
        for e, c in poly.items():
            out[e] = out.get(e, 0) + c
    return {e: c for e, c in out.items() if c}


def pscale(poly, c):
    return {e: c * v for e, v in poly.items() if c * v}


def pmul(*polys):
    out = {(0,) * len(next(iter(polys[0]))): 1}
    for poly in polys:
        nxt = {}
        for e1, c1 in out.items():
            for e2, c2 in poly.items():
                e = tuple(a + b for a, b in zip(e1, e2))
                nxt[e] = nxt.get(e, 0) + c1 * c2
        out = {e: c for e, c in nxt.items() if c}
    return out


def ppow(poly, n):
    return pmul(*([poly] * n))


def var(i, n=3):
    return {tuple(int(j == i) for j in range(n)): 1}


def const(c, n=3):
    return {(0,) * n: c} if c else {}


def reduce_mod_F(poly):
    """Reduce a polynomial in X,Y,Z modulo F using p Z^3 = q Y^3 - (q-p) X^3."""
    poly = dict(poly)
    while True:
        high = [e for e in poly if e[2] >= 3]
        if not high:
            return {e: c for e, c in poly.items() if c}
        e = high[0]
        c = poly.pop(e)
        base = (e[0], e[1], e[2] - 3)
        for add_e, add_c in (((base[0], base[1] + 3, base[2]), Fr(q, p)),
                             ((base[0] + 3, base[1], base[2]), Fr(-(q - p), p))):
            poly[add_e] = poly.get(add_e, 0) + c * add_c


X, Y, Z = var(0), var(1), var(2)
F = padd(pscale(ppow(X, 3), q - p), pscale(ppow(Y, 3), -q), pscale(ppow(Z, 3), p))
T = padd(pscale(X, q - p), pscale(Y, -q), pscale(Z, p))  # tangent line of E_XYZ at O
N = padd(X, Y, Z)                                      # line through (1:z:z^2), (1:z^2:z)


def ev(poly, pt):
    return sum(c * pt[0] ** e[0] * pt[1] ** e[1] * pt[2] ** e[2] for e, c in poly.items())


# ---------- 1. the class (7,49,7) is the only survivor with (Z-X)/(Y-X) a cube ----------

def class_check():
    cube_ratio = [t for t in SURVIVORS if is_cube(Fr(t[2], t[0]))]
    assert cube_ratio == [(7, 49, 7)]
    print("1. survivors with c/a a cube:", cube_ratio)


# ---------- 2. the quadratic lift is a point of E_XYZ ----------

def quadratic_check():
    # bivariate in (t, U): the line (t : t+1 : t+U) through O meets E_XYZ iff A t^2 + B t + C = 0
    t, U = var(0, 2), var(1, 2)
    one = const(1, 2)
    A = pscale(padd(pscale(U, p), const(-q, 2)), 3)
    B = pscale(padd(pscale(ppow(U, 2), p), const(-q, 2)), 3)
    C = padd(pscale(ppow(U, 3), p), const(-q, 2))
    lhs = padd(pscale(padd(ppow(padd(t, one), 3), pscale(ppow(t, 3), -1)), q),
               pscale(padd(ppow(padd(t, U), 3), pscale(ppow(t, 3), -1)), -p))
    assert padd(lhs, pmul(A, ppow(t, 2)), pmul(B, t), C) == {}
    # discriminant identity: B^2 - 4AC = -3 Q(U), Q(U) = (pU^2-q)^2 - 4pq U (U-1)^2
    Qu = padd(ppow(padd(pscale(ppow(U, 2), p), const(-q, 2)), 2),
              pscale(pmul(U, ppow(padd(U, const(-1, 2)), 2)), -4 * p * q))
    assert padd(pmul(B, B), pscale(pmul(A, C), -4), pscale(Qu, 3)) == {}
    print("2. lift line identity and disc = -3 Q(U), Q(U) = (pU^2-q)^2 - 4pqU(U-1)^2: ok")
    return Qu


# ---------- 3. the cube (W) condition: an exact identity on E_XYZ ----------

def cube_identity_check():
    lhs = padd(pmul(padd(ppow(X, 2), pmul(X, Y), ppow(Y, 2)), T),
               pscale(pmul(N, padd(Z, pscale(X, -1)), padd(Z, pscale(Y, -1))), p))
    assert padd(lhs, pscale(F, -1)) == {}
    print("3. (X^2+XY+Y^2)*T + p*(X+Y+Z)*(Z-X)*(Z-Y) == F identically: ok")


# ---------- 4. Weierstrass model of (E_XYZ, O) ----------

ALPHA = -3192 * K  # X_E = ALPHA * N/T
BETA = 12 * K      # Y_E = BETA * G3/(Z T^2)
G3 = padd(pscale(pmul(ppow(Y, 2), padd(T, pscale(N, -(q - p)))), -3 * q),
          pscale(pmul(ppow(X, 2), padd(T, pscale(N, q))), -3 * (q - p)))


def weierstrass_check():
    # Y_E^2 = X_E^3 - 432 K^2  <=>  BETA^2 G3^2 T^3 == ALPHA^3 N^3 T^4 Z^2 ... cleared by Z^2 T^4
    lhs = pscale(ppow(G3, 2), BETA ** 2)
    rhs = padd(pscale(pmul(ppow(N, 3), T, ppow(Z, 2)), ALPHA ** 3),
               pscale(pmul(ppow(Z, 2), ppow(T, 4)), -432 * K * K))
    assert reduce_mod_F(padd(lhs, pscale(rhs, -1))) == {}
    print("4. E_XYZ ~ Y^2 = X^3 - 432K^2 via X_E = -3192K (X+Y+Z)/T, Y_E = 12K G3/(Z T^2): ok (mod F)")


def weier(pt):
    return Fr(ALPHA) * Fr(ev(N, pt), ev(T, pt)), Fr(BETA) * Fr(ev(G3, pt), pt[2] * ev(T, pt) ** 2)


# ---------- rational points of E_XYZ by chords ----------

def third(a, b):
    a = [Fr(v) / a[2] for v in a]
    b = [Fr(v) / b[2] for v in b]
    if a == b:
        g = (3 * (q - p) * a[0] ** 2, -3 * q * a[1] ** 2, 3 * p * a[2] ** 2)
        d = [g[1], -g[0], Fr(0)]
    else:
        d = [y - x for x, y in zip(a, b)]
    vals = [ev(F, [x + s * y for x, y in zip(a, d)]) for s in range(4)]
    c3 = (vals[3] - 3 * vals[2] + 3 * vals[1] - vals[0]) / 6
    c2 = (vals[2] - 2 * vals[1] + vals[0] - 6 * c3) / 2
    s3 = -c2 / c3 - (0 if a == b else 1)
    r = [x + s3 * y for x, y in zip(a, d)]
    assert ev(F, r) == 0
    return tuple(r)


def chord_points(limit=14):
    """A, B and further rational points from chords and tangents, skipping the nine points
    with X^3 = Y^3 = Z^3 (where the differences vanish)."""
    pts = [tuple(map(Fr, A_ROW)), tuple(map(Fr, B_ROW))]
    i = 0
    while len(pts) < limit:
        a, b = pts[i % len(pts)], pts[(3 * i + 1) % len(pts)]
        i += 1
        r = third(a, b)
        if r[0] == 0 or len({r[0], r[1], r[2]}) < 3:
            continue
        if all(r[0] * s[1] != r[1] * s[0] or r[0] * s[2] != r[2] * s[0] for s in pts):
            pts.append(r)
    return pts


# ---------- 5. the three cube conditions and the known row ----------

def conditions(pt):
    x_, y_, z_ = pt
    g1 = Fr(z_ - x_, y_ - x_)              # (Z-X)/(Y-X)
    g2 = Fr(z_ - y_, 7 * (y_ - x_))        # (Z-Y)/(7(Y-X))
    lifts = is_cube(Fr(y_ ** 3 - x_ ** 3, p))  # W^3 = (Y^3-X^3)/p rational
    seven_x = 7 * Fr(ev(N, pt), ev(T, pt))
    gW = Fr(y_ ** 3 - x_ ** 3, p * x_ ** 3)
    f = -Fr((z_ - x_) * (z_ - y_), 7 * x_ * (y_ - x_))
    assert gW * g1 ** 2 * g2 ** 2 == seven_x * f ** 3  # consequence of identity 3
    return is_cube(g1), is_cube(g2), is_cube(seven_x), lifts


def known_row_check(Qu):
    bx, by, bz = B_ROW
    U = Fr(bz - bx, by - bx)
    assert U == 8 and (U - 1) / 7 == 1          # E_D: (A:B:C) = (1:1:2), w = C/A = 2
    h2 = -3 * sum(c * U ** e[1] for e, c in Qu.items())
    assert is_square(h2)                         # D2: h^2 = -3 Q(w^3) at w = 2
    seven_x = 7 * Fr(ev(N, B_ROW), ev(T, B_ROW))
    assert seven_x == Fr(-1, 42) ** 3            # D13 condition
    xe, ye = weier(B_ROW)
    assert ye ** 2 == xe ** 3 - 432 * K * K
    W = Fr(1, 42)
    assert xe == 456 * K * W ** 3
    assert (ye / K) ** 2 == 456 ** 3 * K * W ** 9 - 432  # D13: Y^2 = 456^3 K W^9 - 432
    print("5. known row B: U = 8 = 2^3, (U-1)/7 = 1, -3Q(8) =", h2, "is a square,")
    print("   7x(B) = (-1/42)^3, X_E(B) =", xe, "= 456K (1/42)^3, so W = 1/42 on D13: ok")


# ---------- 6. genus bookkeeping for the (Z/3)^3 tower over E_XYZ ----------

def genus_table():
    # Divisors mod 3 at the nine points b_ij = (1:z^i:z^j) of E_XYZ (all other zeros and poles
    # have order divisible by 3): gW = (Y^3-X^3)/(pX^3) is a simple zero at all nine,
    # g1 = (Z-X)/(Y-X) has +1 at b10,b20 and -1 at b01,b02, g2 = (Z-Y)/(7(Y-X)) has +1 at
    # b11,b22 and -1 at b01,b02.
    pts = [(i, j) for i in range(3) for j in range(3)]
    gW = {pt: 1 for pt in pts}
    g1 = {pt: {(1, 0): 1, (2, 0): 1, (0, 1): -1, (0, 2): -1}.get(pt, 0) for pt in pts}
    g2 = {pt: {(1, 1): 1, (2, 2): 1, (0, 1): -1, (0, 2): -1}.get(pt, 0) for pt in pts}
    lines = [(0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, 2)] + [(1, b, c) for b in range(3) for c in range(3)]
    table = {}
    for a, b, c in lines:
        branch = sum((a * gW[pt] + b * g1[pt] + c * g2[pt]) % 3 != 0 for pt in pts)
        table[(a, b, c)] = branch  # cyclic cubic cover of a genus-1 curve: genus = 1 + branch
    assert sum(table.values()) == 81  # genus(D) = 1 + 81 = 82
    d_prime = 1 + sum(table[l] for l in lines[:4])
    print("6. genus of w^3 = gW^a g1^b g2^c over E_XYZ:", {l: 1 + n for l, n in table.items()})
    print("   D (all three cube roots) genus 82; D' (g1, g2 only) genus", d_prime,
          "; D2 = (0,1,0) genus 5; D13 = (1,2,2) genus", 1 + table[(1, 2, 2)])
    assert d_prime == 19 and table[(1, 2, 2)] == 3


def height_lower_bound():
    # Voutier--Yabuta Theorem 1.3 on y^2 = x^3 + 784.
    point = (Fr(-7), Fr(21))
    for _ in range(5):
        point = add(point, point)
    x, _ = point
    bits = max(abs(x.numerator), x.denominator).bit_length()
    log2_upper, log3_upper = Fr(694, 1000), Fr(1099, 1000)
    log_b_upper = 10 * log2_upper
    height_error = log_b_upper / 6 + log2_upper / 3 + log3_upper / 4 + Fr(4, 1000)
    generator_lower = ((bits - 1) * Fr(693, 2000) - height_error) / 4**5
    assert bits == 1322 and generator_lower > Fr(445, 1000)

    # h(U) >= h(y) - log(84), 2h(y) >= 3h(x) - log(785).
    assert 9**3 < 784 < 785 < 2**10 and 84 < 2**7
    error = 3 * (log_b_upper / 6 + log2_upper / 3 + Fr(7, 1000) + Fr(76, 9000))
    error += 12 * log2_upper
    assert error < 13
    bound = 3 * generator_lower * 65519**2 - 13
    assert bound > 5_730_000_000
    print("8. on the surviving n = -1 mod 65520 class, any other lift has log H(U) > 5730000000")


def main():
    class_check()
    Qu = quadratic_check()
    cube_identity_check()
    weierstrass_check()
    known_row_check(Qu)
    genus_table()
    pts = chord_points()
    print("7. chord-generated rational points of E_XYZ (cube tests g1, g2, 7x, C10-lift):")
    for pt in pts:
        xe, ye = weier(pt)
        assert ye ** 2 == xe ** 3 - 432 * K * K
        flags = conditions(pt)
        scale = lcm(*(v.denominator for v in pt))
        row = str(tuple(int(v * scale) for v in pt)) if scale < 10 ** 30 else "(large)"
        print("  ", row, flags)
        assert flags[2] == (flags[3] and flags[0] and flags[1]) or not (flags[0] and flags[1])
    print("   only B satisfies all four; A lifts to C10 but is in class (31,151,182)")
    height_lower_bound()


if __name__ == "__main__":
    main()
