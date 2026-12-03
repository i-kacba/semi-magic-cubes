"""Checks for three_point_twist.md (pure Python, exact integers).

    python3 -B three_point_twist.py > three_point_twist.log

Rows of a grid with row-gap ratio lam = q/p are points of the plane cubic
D: (q-p)X^3 - qY^3 + pZ^3 = 0, and a set of rows lies on one cubic twist of
C_lam exactly when the values Y^3 - X^3 agree in Q*/Q*^3.  The group law below
is the chord-tangent law on D with origin O = (1:1:1), the image of the
rational point at infinity (1:1:1:0) of every twist.

1. The 1,477 primitive two-row configurations of seeds-20000.txt, grouped by
   ratio and by twist class.
2. Kummer-type bridge: on the source ratio the twist class is not constant on
   cosets of 3<A,B>; each difference is certified by one cubic character.
3. Fixed-ratio collisions: for every configuration, the positive points
   mA + nB with |m|,|n| <= N, grouped by twist class (cubic-residue
   signatures at 40 split primes, then an exact cube test).
4. The same search in the whole group D(Q) of the source ratio (rank 5),
   with every basis coefficient in [-M_FULL, M_FULL].
"""

from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt
from multiprocessing import Pool

SEEDS = "seeds-20000.txt"
SOURCE = ((24, 55, 206), (115, 178, 619))      # p = 152551, q = 8727992
N_ALL, N_SOURCE = 12, 30
M_FULL = 6
# Basis of D(Q) for the source ratio, origin O = (1:1:1).  Obtained with PARI 2.19
# on E: V^2 = U^3 + 16(pq(q-p))^2, which receives D by the 3-isogeny
# (X:Y:Z) -> (4pq YZ/X^2, 4pq(2q(Y^3-X^3)/X^3 + p + q)).  ellrank(E) gives rank
# bounds 5 and 5, ellsaturation(E, ., 1000) a basis, and the image of D(Q) is the
# index-27 subgroup where (Y/X)^3 = 1 + (V - 4pq(p+q))/(8pq^2) is a rational
# cube.  An LLL basis of that subgroup (canonical heights) was lifted to D.
SOURCE_BASIS = [(820294314, 684434675, -2332108784), (97763103, -917666833, -3537447521),
                (2452845, -512188, -9425099), (269682, 268103, 26116),
                (958174201478222, 646782586037297, -3238685840573128)]
PRIMES =[l for l in range(7, 2000) if l % 3 == 1 and all(l % d for d in range(2, int(l**0.5) + 1))][:40]


def icbrt(n):
    """Floor of the real cube root of n >= 0 (Newton)."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    while x**3 > n:
        x -= 1
    while (x + 1)**3 <= n:
        x += 1
    return x


def is_cube(n):
    r = icbrt(abs(n))
    return r**3 == abs(n)


def cube_pairs(gap):
    """All (x, y) with 0 < x < y and y^3 - x^3 = gap."""
    for d in range(1, icbrt(gap - 1) + 1):
        quotient, r = divmod(gap, d)
        if r:
            continue
        square, r = divmod(4 * quotient - d * d, 3)
        if r:
            continue
        t = isqrt(square)
        if t * t != square:
            continue
        x, r = divmod(t - d, 2)
        if r or x <= 0:
            continue
        yield x, x + d


# ---------------------------------------------------------------- the cubic D

def normalize(P):
    g = gcd(gcd(P[0], P[1]), P[2])
    P = (P[0] // g, P[1] // g, P[2] // g)
    for t in P:
        if t:
            return P if t > 0 else (-P[0], -P[1], -P[2])
    raise ValueError("zero vector")


def same(P, Q):
    return (P[0] * Q[1] == P[1] * Q[0] and P[0] * Q[2] == P[2] * Q[0]
            and P[1] * Q[2] == P[2] * Q[1])


class Cubic:
    """aX^3 + bY^3 + cZ^3 = 0 with the chord-tangent group law, origin O."""

    def __init__(self, a, b, c, O=(1, 1, 1)):
        g = gcd(gcd(a, b), c)
        self.k = (a // g, b // g, c // g)
        assert self.on(O)
        self.O = O
        self.T = self.third(O, O)

    def on(self, P):
        a, b, c = self.k
        return a * P[0]**3 + b * P[1]**3 + c * P[2]**3 == 0

    def third(self, P, Q):
        a, b, c = self.k
        if same(P, Q):
            X, Y, Z = P
            u, v, w = a * X**3, b * Y**3, c * Z**3
            return normalize((X * (v - w), Y * (w - u), Z * (u - v)))
        al = a * P[0]**2 * Q[0] + b * P[1]**2 * Q[1] + c * P[2]**2 * Q[2]
        be = a * P[0] * Q[0]**2 + b * P[1] * Q[1]**2 + c * P[2] * Q[2]**2
        return normalize(tuple(be * s - al * t for s, t in zip(P, Q)))

    def add(self, P, Q):
        return self.third(self.O, self.third(P, Q))

    def neg(self, P):
        return self.third(P, self.T)

    def mul(self, k, P):
        if k < 0:
            return self.mul(-k, self.neg(P))
        R, S = self.O, P
        while k:
            if k & 1:
                R = self.add(R, S)
            S = self.add(S, S)
            k >>= 1
        return R


def positive(P):
    """Primitive representative with 0 < X < Y < Z, or None."""
    X, Y, Z = P
    if X == 0:
        return None
    if X < 0:
        X, Y, Z = -X, -Y, -Z
    if Y > X:
        assert Z > Y
        return X, Y, Z
    return None


def signature(n):
    """Invariant of the class of n in Q*/Q*^3: (v_l mod 3, cubic character of the unit part)."""
    n = abs(n)
    out = []
    for l in PRIMES:
        v = 0
        while n % l == 0:
            n //= l
            v += 1
        out.append((v % 3, pow(n % l, (l - 1) // 3, l)))
    return tuple(out)


def witness_prime(n1, n2):
    """A split prime whose cubic signature separates the classes of n1, n2, or None."""
    for l, s, t in zip(PRIMES, signature(n1), signature(n2)):
        if s != t:
            return l
    return None


def value(P):
    return P[1]**3 - P[0]**3


# -------------------------------------------------------------- configurations

def configurations():
    seen, out = set(), []
    with open(SEEDS) as fh:
        for line in fh:
            p, q = map(int, line.split())
            rows = []
            for x, y in cube_pairs(p):
                z = icbrt(x**3 + q)
                if z**3 == x**3 + q:
                    rows.append((x, y, z))
            assert len(rows) == 2
            g = 0
            for r in rows:
                for t in r:
                    g = gcd(g, t)
            key = tuple(sorted(tuple(t // g for t in r) for r in rows))
            if key in seen:
                continue
            seen.add(key)
            out.append(key)
    return out


def gaps(rows):
    (x, y, z) = rows[0]
    return y**3 - x**3, z**3 - x**3


def by_ratio(confs):
    groups = defaultdict(list)
    for rows in confs:
        p, q = gaps(rows)
        groups[Fraction(q, p)].append(rows)
    multi = {lam: rs for lam, rs in groups.items() if len(rs) > 1}
    print(f"[1] {len(confs)} primitive two-row configurations, {len(groups)} distinct ratios q/p")
    print(f"    ratios carrying two configurations (two twists with two rows each): {len(multi)}")
    for lam, rs in sorted(multi.items()):
        classes = [gaps(r)[0] for r in rs]
        same_twist = [(i, j) for i in range(len(classes)) for j in range(i)
                      if witness_prime(classes[i], classes[j]) is None
                      and is_cube(classes[i] * classes[j]**2)]
        verdict = "SAME TWIST (four rows on one twist)" if same_twist else "twist classes pairwise distinct"
        print(f"    lam = {lam}: rows {rs}, primitive gaps p = {classes}, {verdict}")


# ------------------------------------------------------------- Kummer bridge

def kummer_bridge():
    p, q = gaps(SOURCE)
    D = Cubic(q - p, -q, p)
    A, B = (normalize(r) for r in SOURCE)
    assert D.on(A) and D.on(B)
    print(f"[2] source ratio q/p = {q}/{p} on D: {D.k[0]}X^3 {D.k[1]:+}Y^3 {D.k[2]:+}Z^3 = 0")
    R_list = {"A": A, "B": B, "A+B": D.add(A, B), "A-B": D.add(A, D.neg(B))}
    for name, R in R_list.items():
        for k in (1, 2):
            S = D.add(A, D.mul(3 * k, R))
            l = witness_prime(value(S), p)
            assert l is not None
            print(f"    A + {3 * k}({name}): class of Y^3-X^3 differs from the class of p at l = {l}"
                  f" (point {'positive' if positive(S) else 'not positive'},"
                  f" {max(len(str(abs(t))) for t in S)} digits)")
    print("    so the twist class is not a function on E(Q)/3E(Q), nor on <A,B>/3<A,B>")


# ------------------------------------------------------------ collision search

def scan(args):
    rows, N = args
    p, q = gaps(rows)
    D = Cubic(q - p, -q, p)
    A, B = (normalize(r) for r in rows)
    start = D.mul(-N, B)
    mA = {0: D.O}
    P = D.O
    for m in range(1, N + 1):
        P = D.add(P, A)
        mA[m] = P
    P = D.O
    negA = D.neg(A)
    for m in range(1, N + 1):
        P = D.add(P, negA)
        mA[-m] = P
    buckets = defaultdict(dict)
    for m in range(-N, N + 1):
        P = D.add(mA[m], start)
        for n in range(-N, N + 1):
            pos = positive(P)
            if pos is not None:
                buckets[signature(value(pos))].setdefault(pos, (m, n))
            P = D.add(P, B)
    return rows, len({pos for pts in buckets.values() for pos in pts}), exact_classes(buckets, p)


def exact_classes(buckets, p):
    """Exact classes with at least two points, as (class of p?, [labels])."""
    pclass = signature(p)
    hits = []
    for sig, pts in buckets.items():
        if len(pts) < 2:
            continue
        exact = []                      # exact classes inside one signature bucket
        for pos, mn in pts.items():
            for cls in exact:
                if is_cube(value(cls[0][0]) * value(pos)**2):
                    cls.append((pos, mn))
                    break
            else:
                exact.append([(pos, mn)])
        for cls in exact:
            if len(cls) >= 2:
                in_p = sig == pclass and is_cube(p * value(cls[0][0])**2)
                hits.append((in_p, [mn for _, mn in cls]))
    return hits


def collisions(confs):
    jobs = [(rows, N_SOURCE if rows == tuple(sorted(SOURCE)) else N_ALL) for rows in confs]
    total, found = 0, []
    with Pool(8) as pool:
        for rows, count, hits in pool.imap_unordered(scan, jobs, chunksize=4):
            total += count
            for is_p, mn in hits:
                found.append((rows, is_p, mn))
    print(f"[3] distinct positive points mA+nB: {total} over {len(confs)} configurations"
          f" (|m|,|n| <= {N_ALL}; <= {N_SOURCE} for the source ratio)")
    trivial = [f for f in found if f[1] and sorted(f[2]) == [(0, 1), (1, 0)]]
    other = [f for f in found if f not in trivial]
    print(f"    classes with two or more positive points: {len(found)};"
          f" the seed pair {{A, B}} in the class of p: {len(trivial)}")
    for rows, is_p, mn in other:
        tag = "THIRD ROW ON THE SEED TWIST" if is_p else "new twist with two positive rows"
        print(f"    {tag}: rows={rows} coefficients={mn}")
    if not other:
        print("    no other class contains two positive points, and no class contains three")


def multiples(D, g, M):
    out, P, Q, ng = {0: D.O}, D.O, D.O, D.neg(g)
    for k in range(1, M + 1):
        P, Q = D.add(P, g), D.add(Q, ng)
        out[k], out[-k] = P, Q
    return out


def full_group():
    p, q = gaps(SOURCE)
    D = Cubic(q - p, -q, p)
    gens = [normalize(P) for P in SOURCE_BASIS]
    assert all(D.on(P) for P in gens)
    A, B = (normalize(r) for r in SOURCE)
    assert same(A, D.neg(gens[0])) and same(B, D.add(D.neg(gens[0]), gens[3]))
    mult = [multiples(D, g, M_FULL) for g in gens]
    layer = {(): D.O}
    for m in mult[:-1]:
        layer = {c + (k,): D.add(P, m[k]) for c, P in layer.items() for k in m}
    buckets, total = defaultdict(dict), 0
    for c, P in layer.items():
        for k, R in mult[-1].items():
            pos = positive(D.add(P, R))
            if pos is not None:
                total += 1
                buckets[signature(value(pos))].setdefault(pos, c + (k,))
    hits = exact_classes(buckets, p)
    print(f"[4] source ratio, all of D(Q): basis of 5 points checked on D, A = -P1, B = -P1 + P4;"
          f" {total} positive points with coefficients in [-{M_FULL}, {M_FULL}]^5")
    for in_p, labels in hits:
        tag = "class of p" if in_p else "OTHER CLASS"
        print(f"    {tag}: {len(labels)} positive points, coefficients {sorted(labels)}")
    if all(in_p and len(labels) == 2 for in_p, labels in hits):
        print("    the only class with two positive points is the seed twist {A, B}")


def main():
    confs = configurations()
    by_ratio(confs)
    kummer_bridge()
    collisions(confs)
    full_group()


if __name__ == "__main__":
    main()
