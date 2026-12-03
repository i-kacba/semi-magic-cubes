"""Ranks of the six axial curves y^3 - x^3 = D of partial additive cube grids.

Needs cypari2 (pip install cypari2, which bundles PARI).  Run from this folder:

    python3 -B axial_marked_rank.py > axial_marked_rank.log      # everything, ~10 min

or one part with --control, --seeds, --grids, --records, --rectangles, --taxicab.

Upper bounds: the 3-isogeny descent of isogeny_descent.py, unconditional since
Q(zeta) has class number one.  Its trial division and linear searches are
replaced here by PARI calls.  Lower bounds: marked points proved independent by
reduction.  If P, Q generate a group of rank <= 1 in the torsion-free E(Q), then
for every prime m some (s:t) in P^1(F_m) has sP + tQ in mE(Q), hence in
mE(F_l) at every good l.  The reduced Tate pairing with E(F_l)[m], l = 1 mod m,
detects mE(F_l).  Images spanning dimension 2 therefore prove independence.
"""

import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations

import cypari2

import isogeny_descent as ide
import zeta_descent as zd

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(60)


# ------------------------------------------------------------ PARI-backed helpers


def factor_int(n):
    n = abs(int(n))
    if n <= 1:
        return {}
    f = pari.factor(n)
    return {int(p): int(e) for p, e in zip(f[0], f[1])}


def split_prime(ell):
    """(a, b) with a^2 - ab + b^2 = ell."""
    s = pari.qfbsolve(pari.Qfb(1, -1, 1), ell)
    a, b = int(s[0]), int(s[1])
    assert a * a - a * b + b * b == ell
    return (a, b)


def _ratplace_init(self, ell):
    self.ell = ell
    self.dim = 1 if ell % 3 == 2 else 2
    if ell % 3 == 1:
        self.z = int(pari.lift((-1 + pari.sqrt(pari.Mod(-3, ell))) / 2))
        assert (self.z * self.z + self.z + 1) % ell == 0


_orig_sqrt_ladic = ide.sqrt_ladic


def sqrt_ladic(r, ell, prec=ide.PREC):
    v = ide.vl(r, ell)
    if v % 2:
        return None
    if ell == 2:
        return _orig_sqrt_ladic(r, ell, prec)
    u = ide.unit_mod(r, ell, prec + 3)
    if pari.kronecker(u, ell) != 1:
        return None
    m = ell ** (prec + 3)
    s = int(pari.lift(pari.sqrt(pari.Mod(u, ell))))
    for _ in range(prec.bit_length() + 3):
        s = (s - (s * s - u) * pow(2 * s, -1, m)) % m
    return Fraction(ell) ** (v // 2) * s


for _mod in (ide, zd):
    _mod.factor_int = factor_int
    _mod.split_prime = split_prime
ide.sqrt_ladic = sqrt_ladic
ide.RatPlace.__init__ = _ratplace_init


# ------------------------------------------------------------ arithmetic


def icbrt(n):
    if n < 0:
        return -icbrt(-n)
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3 + 1)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def is_cube(n):
    return n >= 0 and icbrt(n) ** 3 == n


def cube_free(n):
    """(cf, s) with |n| = cf * s^3 and cf cube-free."""
    cf, s = 1, 1
    for p, e in factor_int(n).items():
        cf *= p ** (e % 3)
        s *= p ** (e // 3)
    return cf, s


def cube_pairs(gap):
    """All integers 0 < a < b with b^3 - a^3 = gap (delta = b - a divides gap)."""
    out = []
    for delta in pari.divisors(gap):
        delta = int(delta)
        if delta**3 >= gap:
            break
        sq, r = divmod(4 * (gap // delta) - delta * delta, 3)
        if r or sq <= 0:
            continue
        t = int(pari.sqrtint(sq))
        a, r = divmod(t - delta, 2)
        if t * t == sq and not r and a > 0:
            out.append((a, a + delta))
    return out


def rational_cube_root(r):
    r = Fraction(r)
    if r < 0:
        return None
    a, b = icbrt(r.numerator), icbrt(r.denominator)
    return Fraction(a, b) if a**3 == r.numerator and b**3 == r.denominator else None


def root_number(D):
    cf, _ = cube_free(D)
    return int(pari.ellrootno(pari.ellinit([0, 0, 0, 0, -432 * cf * cf])))


RANK_CACHE = {}


def rank_bound(D):
    """Unconditional 3-isogeny descent bound for rank E_D(Q), E_D: y^3 - x^3 = D."""
    cf, _ = cube_free(D)
    if cf not in RANK_CACHE:
        RANK_CACHE[cf] = ide.selmer_bound(0, 4 * cf, verbose=False, label=str(cf))
    return RANK_CACHE[cf]


def weierstrass(D, x, y):
    """(A, B) on B^2 = A^3 - 432 D^2 for y^3 - x^3 = D (README map)."""
    x, y = Fraction(x), Fraction(y)
    assert y**3 - x**3 == D and y != x
    return 12 * D / (y - x), -36 * D * (x + y) / (y - x)


def to_point(D, x, y):
    A, B = weierstrass(D, x, y)
    return [pari(f"{A.numerator}/{A.denominator}"), pari(f"{B.numerator}/{B.denominator}")]


def from_point(D, P):
    """Pair (x, y) with y^3 - x^3 = D, or None at a pole of the inverse map."""
    if len(P) == 1:
        return None
    A, B = Fraction(str(P[0])), Fraction(str(P[1]))
    if A == 0:
        return None
    return (-B - 36 * D) / (6 * A), (36 * D - B) / (6 * A)


def model_points(gap, pairs):
    """Cube-free class cf and the marked pairs as points of y^2 = x^3 - 432 cf^2."""
    cf, s = cube_free(gap)
    return cf, [to_point(cf, Fraction(x, s), Fraction(y, s)) for x, y in pairs]


def class_of(r):
    """Cube-free integer in the cube class of the rational r != 0."""
    r = Fraction(abs(r))
    return cube_free(r.numerator * r.denominator**2)[0]


# ------------------------------------------------------------ independence by reduction

PRIMES = [int(p) for p in pari.primes([5, 3000])]


def tate_vectors(D, pts, m, ell):
    """Exponent vectors of the reduced Tate pairing of E(F_l)[m] with the points,
    i.e. their images in E(F_l)/mE(F_l); [] if m does not divide #E(F_l)."""
    c = -432 * D * D
    E = pari.ellinit([0, 0, 0, 0, c], ell)
    if m == 2:
        tors = [[r, pari.Mod(0, ell)] for r in pari.polrootsmod(pari(f"x^3 + {c}"), ell)]
    else:
        tors = []
        for x in pari.polrootsmod(pari.elldivpol(pari.ellinit([0, 0, 0, 0, c]), m), ell):
            y2 = x**3 + c
            if y2 != 0 and pari.issquare(y2):
                tors.append([x, pari.sqrt(y2)])
    basis = []
    for T in tors:  # a basis of E(F_l)[m]
        if not basis:
            basis.append(T)
        elif str(T) not in {str(pari.ellmul(E, basis[0], i)) for i in range(m)}:
            basis.append(T)
            break
    if not basis:
        return []
    omega = pari.znprimroot(ell) ** ((ell - 1) // m)
    logs = {int(pari.lift(omega**e)): e for e in range(m)}
    out = []
    for P in pts:
        Pl = [pari.Mod(P[0], ell), pari.Mod(P[1], ell)]
        out.append([logs[int(pari.lift(pari.elltatepairing(E, T, Pl, m) ** ((ell - 1) // m)))]
                    for T in basis])
    return out


def rank_mod(rows, m):
    rows = [list(r) for r in rows]
    rk = 0
    for col in range(len(rows[0]) if rows else 0):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % m), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], -1, m)
        rows[rk] = [x * inv % m for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % m:
                f = rows[i][col]
                rows[i] = [(x - f * y) % m for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def rank_mod_m(D, pts, m):
    """Lower bound for the F_m-rank of the images of pts in E_D(Q)/mE_D(Q)."""
    cols = [[] for _ in pts]
    best = 0
    for ell in PRIMES:
        if (6 * D) % ell == 0 or (ell - 1) % m:
            continue
        if any(pari.denominator(c) % ell == 0 for P in pts for c in P):
            continue
        tv = tate_vectors(D, pts, m, ell)
        for i in range(len(pts)):
            cols[i].extend(tv[i] if tv else [])
        best = rank_mod(cols, m) if cols[0] else 0
        if best == len(pts):
            break
    return best


def independent(D, pts, ms=(2, 3, 5)):
    return any(rank_mod_m(D, pts, m) == len(pts) for m in ms)


def certified_rank(gap, pairs):
    """Largest number of marked points proved independent (at least 1: a
    positive rational pair has infinite order)."""
    cf, pts = model_points(gap, pairs)
    for r in range(len(pts), 1, -1):
        if any(independent(cf, list(sub)) for sub in combinations(pts, r)):
            return r
    return 1


# ------------------------------------------------------------ alpha-hat phases


def alphah_rank(gap, pairs):
    """F_3-dimension spanned by alpha-hat(P) = B - 12 cf sqrt(-3) of the marked
    points (README 3-isogeny descent).  Localisation at the places of
    S = {2, 3, primes of cf} is injective on the span of zeta and pi/pibar."""
    cf, s = cube_free(gap)
    places = [ide.MinusPlace(ell) for ell in ide.bad_primes(Fraction(0), Fraction(4 * cf))]
    vecs = []
    for x, y in pairs:
        A, B = weierstrass(cf, Fraction(x, s), Fraction(y, s))
        beta = (B - 12 * cf, -24 * cf)  # B - 12 cf (1 + 2 zeta)
        vecs.append([c for mp in places for c in mp.cls_pair(*beta)])
    return zd.rank(vecs, len(vecs[0]))


# ------------------------------------------------------------ grids


def marked_points(values):
    """values[i][j] = A_i + B_j (two or three rows of three).  Returns
    {('H', j, l) | ('V', i, k): (gap, pairs)}, pairs (x, y) with y^3 - x^3 = gap > 0
    over the lines where both cells are cubes."""
    def pairs(cells):
        out = []
        for a, b in cells:
            a, b = min(a, b), max(a, b)
            ra, rb = rational_cube_root(a), rational_cube_root(b)
            if ra is not None and rb is not None:
                out.append((ra, rb))
        return out
    rows = range(len(values))
    out = {}
    for j, l in combinations(range(3), 2):
        out[("H", j, l)] = (abs(values[0][l] - values[0][j]),
                            pairs((values[i][j], values[i][l]) for i in rows))
    for i, k in combinations(rows, 2):
        out[("V", i, k)] = (abs(values[k][0] - values[i][0]),
                            pairs((values[i][j], values[k][j]) for j in range(3)))
    return out


def load_seeds(path="seeds-20000.txt"):
    with open(path) as fh:
        return [tuple(map(int, line.split())) for line in fh if line.strip()]


def seed_rows(p, q):
    return sorted(a**3 for a, _ in cube_pairs(p) if is_cube(a**3 + q))


def primitive_seeds():
    """One two-row seed per gap pair up to a common cube factor."""
    seen, out = set(), []
    for p, q in load_seeds():
        g = math.prod(pr ** (e // 3) for pr, e in factor_int(math.gcd(p, q)).items())
        if (p // g**3, q // g**3) not in seen:
            seen.add((p // g**3, q // g**3))
            out.append((p, q))
    return out


def seed_grid(p, q):
    s1, s2 = seed_rows(p, q)
    return [[s + t for t in (0, p, q)] for s in (s1, s2)]


def eight_cube_grids(p, q):
    """Positive integer third rows with exactly two cubes, for the seed's two rows."""
    full = seed_rows(p, q)
    cands = {a**3 for a, _ in cube_pairs(p)} | {a**3 for a, _ in cube_pairs(q)}
    cands |= {a**3 - p for a, _ in cube_pairs(q - p)}
    out = []
    for s in sorted(cands - set(full)):
        row = [s, s + p, s + q]
        n = sum(map(is_cube, row))
        if n == 3:
            raise RuntimeError(f"nine cubes: {p} {q} {s}")
        values = [[b + t for t in (0, p, q)] for b in full] + [row]
        flat = [v for r in values for v in r]
        if n == 2 and min(flat) > 0 and len(set(flat)) == 9:
            out.append(values)
    return out


def show(values):
    def cell(v):
        r = rational_cube_root(v)
        return f"{r}^3" if r is not None else str(v)
    return "\n".join("    " + "  ".join(cell(v) for v in row) for row in values)


# ------------------------------------------------------------ reports


def control():
    print("== control: 3-isogeny descent bound vs. PARI ellrank and analytic rank")
    for D in (6, 7, 9, 13, 15, 17, 19, 20, 22, 26, 37, 43, 65, 91, 133, 721, 1729, 4921,
              5187, 1983163):
        E = pari.ellinit([0, 0, 0, 0, -432 * D * D])
        er = pari.ellrank(E)
        ar = int(pari.ellanalyticrank(E)[0]) if D < 10**6 else None
        print(f"  D={D:>8} root number {root_number(D):+d}, descent <= {rank_bound(D)}, "
              f"ellrank [{er[0]},{er[1]}], analytic rank {ar}")
    print("  independence test on E_7 (rank 1) and E_91 (rank 2), P1=(5,6), P2=(-3,4):")
    E7 = pari.ellinit([0, 0, 0, 0, -432 * 49])
    G = to_point(7, 1, 2)
    print("    G vs nG, n=2,3,5,6:", [independent(7, [G, pari.ellmul(E7, G, n)]) for n in (2, 3, 5, 6)])
    E91 = pari.ellinit([0, 0, 0, 0, -432 * 91 * 91])
    P1, P2 = to_point(91, 5, 6), to_point(91, -3, 4)
    mul = lambda P, n: pari.ellmul(E91, P, n)
    print("    (P1,P2), (2P1,2P2), (6P1,6P2), (P1,2P1), (P1,P2,P1+P2):",
          independent(91, [P1, P2]), independent(91, [mul(P1, 2), mul(P2, 2)]),
          independent(91, [mul(P1, 6), mul(P2, 6)]), independent(91, [P1, mul(P1, 2)]),
          independent(91, [P1, P2, pari.elladd(E91, P1, P2)]))
    # alpha-hat(P) = B - 12 D sqrt(-3) equals zeta (y - zeta^2 x)/(y - zeta x) mod cubes
    agree = []
    for D, prs in ((7, [(1, 2), (Fraction(17, 38), Fraction(73, 38))]), (91, [(5, 6), (-3, 4)]),
                   (3367, [(2, 15), (9, 16), (33, 34)]), (49959, [(17, 38), (73, 76)])):
        for x, y in prs:
            x, y = Fraction(x), Fraction(y)
            B = weierstrass(D, x, y)[1]
            num = zd.emul((0, 1), (y + x, x))  # zeta (y - zeta^2 x), zeta^2 = -1 - zeta
            ok = True
            for ell in ide.bad_primes(Fraction(0), Fraction(4 * D)):
                mp = ide.MinusPlace(ell)
                lhs = mp.cls_pair(B - 12 * D, -24 * D)
                rhs = tuple((s - t) % 3 for s, t in zip(mp.cls_pair(*num), mp.cls_pair(y, -x)))
                ok &= lhs == rhs
            agree.append(ok)
    print(f"  alpha-hat closed form agrees at every place of S for {sum(agree)} of {len(agree)} points")
    E3367 = pari.ellinit([0, 0, 0, 0, -432 * 3367**2])
    Q0, Q1, Q2 = (to_point(3367, x, y) for x, y in ((2, 15), (9, 16), (33, 34)))
    print("  on E_3367: (9,16) + (33,34) = (2,15):", pari.elladd(E3367, Q1, Q2) == Q0)


def seeds_report():
    seeds = primitive_seeds()
    print(f"== two-row seeds: {len(load_seeds())} in seeds-20000.txt, {len(seeds)} up to a common cube")
    per, nrank2, maxb, allminus = Counter(), Counter(), Counter(), 0
    ex_rank1, ex_two = None, None
    for p, q in seeds:
        cur = marked_points(seed_grid(p, q))
        cert = {k: certified_rank(g, prs) for k, (g, prs) in cur.items()}
        bnd = {k: rank_bound(g) for k, (g, _) in cur.items()}
        for k in cur:
            per[(k, len(cur[k][1]), cert[k])] += 1
        nrank2[sum(c >= 2 for c in cert.values())] += 1
        maxb[max(bnd.values())] += 1
        allminus += all(root_number(g) == -1 for g, _ in cur.values())
        if min(cert.values()) == 1:
            ex_rank1 = (p, q, cert, bnd)
        if max(bnd.values()) == 2 and ex_two is None:
            ex_two = (p, q, cert, bnd)
    print("  (curve, #marked, certified rank):", sorted(per.items()))
    print("  seeds by number of the four axial curves with certified rank >= 2:", sorted(nrank2.items()))
    print("  seeds with all four root numbers -1:", allminus)
    print("  seeds by largest descent bound of the four curves:", sorted(maxb.items()))
    print("  the only rank-one curve:", ex_rank1)
    print("  first seed with every descent bound 2 (all four ranks exactly 2):", ex_two)


def grids_report():
    grids = [g for p, q in load_seeds() for g in eight_cube_grids(p, q)]
    print(f"== eight-cube grids from the two-row seeds (positive, distinct): {len(grids)}")
    per, n2, best3, roots = Counter(), Counter(), Counter(), Counter()
    for values in grids:
        mp = marked_points(values)
        certs, has3, par3, nplus = [], False, False, 0
        for key, (gap, prs) in mp.items():
            c = certified_rank(gap, prs)
            w = root_number(gap)
            per[(len(prs), c)] += 1
            certs.append(c)
            has3 |= c >= 3
            par3 |= c >= 2 and w == -1
            nplus += w == 1
        n2[sum(c >= 2 for c in certs)] += 1
        best3[(has3, par3)] += 1
        roots[nplus] += 1
    print("  (#marked, certified rank):", sorted(per.items()))
    print("  grids by number of the six axial curves with certified rank >= 2:", sorted(n2.items()))
    print("  grids by number of axial root numbers +1:", sorted(roots.items()))
    print("  (certified rank-3 curve, curve with rank >= 2 certified and root number -1):",
          sorted(best3.items()))


def records():
    print("== record 1: a two-row grid whose four axial curves all have rank exactly 2")
    p, q = 721, 35929
    values = seed_grid(p, q)
    print(show(values))
    for key, (gap, prs) in sorted(marked_points(values).items()):
        print(f"  {key}: gap {gap}, class {cube_free(gap)[0]}, marked {len(prs)}, "
                  f"certified rank {certified_rank(gap, prs)}, descent bound {rank_bound(gap)}")
    print("== record 2: an eight-cube grid with a rank-one axial curve carrying three marked points")
    p, q = 3475953241, 21076554688  # the only seed with a rank-one curve: columns 0,2 give E_7
    rows = seed_grid(p, q)
    E7 = pari.ellinit([0, 0, 0, 0, -432 * 49])
    G = to_point(7, 1, 2)
    x, z = from_point(7, pari.ellmul(E7, G, -4))
    s = icbrt(q // 7)  # q = 7 * 1444^3
    base = (x * s) ** 3
    values = [[Fraction(v) for v in r] for r in rows] + [[base, base + p, base + q]]
    M = math.lcm(*(rational_cube_root(v).denominator for r in values for v in r
                   if rational_cube_root(v) is not None))
    values = [[int(v * M**3) for v in r] for r in values]
    print(f"  third row from -4G on E_7, G = (1, 2); common scale {M}:")
    print(show(values))
    assert sum(is_cube(v) for r in values for v in r) == 8
    for key, (gap, prs) in sorted(marked_points(values).items()):
        cf = cube_free(gap)[0]
        line = (f"  {key}: class {cf}, marked {len(prs)}, root number {root_number(gap):+d}, "
                f"descent bound {rank_bound(gap)}, certified rank {certified_rank(gap, prs)}, "
                f"alpha-hat rank {alphah_rank(gap, prs)}")
        if cf == 7:
            sc = cube_free(gap)[1]
            ns = []
            for a, b in prs:
                P = to_point(7, a / sc, b / sc)
                ns.append(next(n for n in range(-20, 21) if n and pari.ellmul(E7, G, n) == P))
            line += f", marked points = n*G with n = {ns}"
        print(line)


def torsion_class(n):
    """Class 1 or 2, the only cube classes with rational torsion on E_n."""
    n = abs(n)
    return is_cube(n) or (n % 2 == 0 and is_cube(n // 2))


def pair_rank_mod(gap, pairs, m):
    """F_m-rank lower bound for marked pairs on the unreduced model of |gap|
    (no factorisation needed: reduction is good at every l prime to 6 gap)."""
    D = abs(gap)
    pts = [to_point(D, *(pr if gap > 0 else pr[::-1])) for pr in pairs]
    return rank_mod_m(D, pts, m)


def multiples_block(a, b, k, l):
    """Rows kG, lG for G = (a, b) on E_(b^3 - a^3), scaled to integers, or None."""
    h = b**3 - a**3
    E = pari.ellinit([0, 0, 0, 0, -432 * h * h])
    G = to_point(h, a, b)
    prs = [from_point(h, pari.ellmul(E, G, n)) for n in (k, l)]
    if None in prs:
        return None
    (xa, xb), (xc, xd) = prs
    M = math.lcm(*(Fraction(z).denominator for z in (xa, xb, xc, xd)))
    blk = tuple(int(z * M) for z in (xa, xb, xc, xd))
    return blk if 0 not in blk and blk[0] != blk[2] else None


def rectangles(B=40, K=5, B_all=10, K_all=3):
    print(f"== rectangles with dependent rows: P = kG, Q = lG, G = (a, b), |a|,|b| <= {B}, "
          f"1 <= k <= {K}, |l| <= {K}, gcd(k, l) = 1, l != +-k")
    stats, surv = Counter(), []
    for k in range(1, K + 1):
        for l in range(-K, K + 1):
            if l == 0 or abs(l) == k or math.gcd(k, l) != 1 or 0 < l < k:
                continue
            for a in range(-B, B + 1):
                for b in range(a + 1, B + 1):
                    if math.gcd(a, b) != 1 or torsion_class(b**3 - a**3):
                        continue
                    small = abs(a) <= B_all and abs(b) <= B_all and k <= K_all and abs(l) <= K_all
                    blk = multiples_block(a, b, k, l)
                    if blk is None:
                        continue
                    pos = min(blk) > 0
                    if not (pos or small):
                        continue
                    xa, xb, xc, xd = blk
                    v = xc**3 - xa**3
                    if torsion_class(v):
                        stats["vertical class 1 or 2"] += 1
                        continue
                    cols = [(xa, xc), (xb, xd)]
                    r2 = pair_rank_mod(v, cols, 2)
                    r3 = pair_rank_mod(v, cols, 3) if r2 < 2 or small else None
                    stats[("positive" if pos else "signed", "mod2", r2, "mod3", r3)] += 1
                    if max(r2, r3 or 0) < 2:
                        surv.append((k, l, a, b, blk))
    for key, n in sorted(stats.items(), key=str):
        print(f"  {key}: {n}")
    print("  vertical pairs not proved independent:", surv)


def taxicab(N=400):
    print(f"== integer rectangles a^3 + d^3 = b^3 + c^3, a < b < c < d <= {N}, primitive")
    sums = defaultdict(list)
    for x in range(1, N + 1):
        for y in range(x, N + 1):
            sums[x**3 + y**3].append((x, y))
    stats = Counter()
    for reps in sums.values():
        for r1, r2 in combinations(reps, 2):
            a, b, c, d = sorted(r1 + r2)
            if math.gcd(math.gcd(a, b), math.gcd(c, d)) != 1:
                continue
            h, v = b**3 - a**3, c**3 - a**3
            if torsion_class(h) or torsion_class(v):
                stats["class 1 or 2"] += 1
                continue
            rh = pair_rank_mod(h, [(a, b), (c, d)], 2)
            rv = pair_rank_mod(v, [(a, c), (b, d)], 2)
            stats[(min(rh, rv), max(rh, rv))] += 1
    print("  (smaller, larger) F_2-rank of the two marked pairs in E(Q)/2E(Q):", sorted(stats.items(), key=str))


if __name__ == "__main__":
    parts = {"--control": control, "--seeds": seeds_report, "--grids": grids_report,
             "--records": records, "--rectangles": rectangles, "--taxicab": taxicab}
    chosen = [f for flag, f in parts.items() if flag in sys.argv] or list(parts.values())
    for f in chosen:
        f()
        sys.stdout.flush()
