"""Eisenstein 3x3 additive grids of cubes: classification and rationality tests.

  python3 -B eisenstein_rationality.py classify 1500   # grids with root norm <= bound, up to symmetry
  python3 -B eisenstein_rationality.py tbeta           # three rows for the twisted gap pair of section 3
  python3 -B eisenstein_rationality.py realgap 200     # grids whose nine cubes share one w-coefficient
  python3 -B eisenstein_rationality.py extend 1500     # maximal additive grids containing the records
  /tmp/mltvenv/bin/python -B eisenstein_rationality.py realgap-elliptic 600 4   # needs cypari2

Elements of K = Q(w), w^2 + w + 1 = 0, are pairs (a, b) = a + b*w of Fractions.
A grid is v[i][j] = A_i + B_j with nine distinct cubes of K (README equivalence).
Symmetries: row and column permutations, transposition, complex conjugation and
homotheties v -> c^3 v with c in K* (these include rational homotheties and -1).
"""
import itertools
import sys
from fractions import Fraction as F


def mul(u, v):
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])


def add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def sub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def conj(u):
    return (u[0] - u[1], -u[1])


def norm(u):
    return u[0] * u[0] - u[0] * u[1] + u[1] * u[1]


def inv(u):
    n = norm(u)
    c = conj(u)
    return (F(c[0]) / n, F(c[1]) / n)


def div(u, v):
    return mul(u, inv(v))


def cube(r):
    return mul(mul(r, r), r)


# ------------------------------------------------------------------ search
def grids(norm_bound):
    """All (A, B) with A_0 + B_0 the first cell, from integral roots of bounded norm."""
    R = int(norm_bound**0.5) + 2
    roots = [(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1) if 0 < norm((a, b)) <= norm_bound]
    cubes = sorted({cube(r) for r in roots})
    cube_set = set(cubes)
    by_gap = {}
    for s in cubes:
        for t in cubes:
            if s != t:
                by_gap.setdefault(sub(t, s), []).append(s)
    pairs = {}
    for d, starts in by_gap.items():
        if len(starts) >= 3:
            for s in starts:
                pairs.setdefault(s, []).append(d)
    groups = {}
    for s, ds in pairs.items():
        for d1, d2 in itertools.combinations(sorted(ds), 2):
            groups.setdefault((d1, d2), []).append(s)
    out = []
    for (d1, d2), starts in groups.items():
        for trio in itertools.combinations(starts, 3):
            vals = [add(s, e) for s in trio for e in ((0, 0), d1, d2)]
            if len(set(vals)) == 9 and set(vals) <= cube_set:
                out.append([[add(s, e) for e in ((0, 0), d1, d2)] for s in trio])
    return out


# ------------------------------------------------------------- symmetries
PERMS = list(itertools.permutations(range(3)))


def transform(g, rp, cp, tr, cj):
    h = [[g[rp[i]][cp[j]] for j in range(3)] for i in range(3)]
    if tr:
        h = [[h[j][i] for j in range(3)] for i in range(3)]
    if cj:
        h = [[conj(x) for x in row] for row in h]
    return h


def normalized(g):
    """Divide by the first cell: the representative of the homothety class with v00 = 1."""
    b = g[0][0]
    return tuple(tuple(div(x, b)) for row in g for x in row)


def key(g):
    return min(
        normalized(transform(g, rp, cp, tr, cj))
        for rp in PERMS for cp in PERMS for tr in (0, 1) for cj in (0, 1)
    )


def twists(g):
    """Symmetries s (with conjugation) such that conj(g) equals s(g) up to homothety."""
    target = normalized(transform(g, (0, 1, 2), (0, 1, 2), 0, 1))
    found = []
    for rp in PERMS:
        for cp in PERMS:
            for tr in (0, 1):
                if normalized(transform(g, rp, cp, tr, 0)) == target:
                    found.append((rp, cp, tr))
    return found


def stabilizer(g):
    base = normalized(g)
    return [
        (rp, cp, tr)
        for rp in PERMS for cp in PERMS for tr in (0, 1)
        if (rp, cp, tr) != ((0, 1, 2), (0, 1, 2), 0) and normalized(transform(g, rp, cp, tr, 0)) == base
    ]


def gaps(g):
    A = [sub(g[i][0], g[0][0]) for i in (1, 2)]
    B = [sub(g[0][j], g[0][0]) for j in (1, 2)]
    return A + B


def is_rational_ratio(u, v):
    q = div(u, v)
    return q[1] == 0


def fmt(u):
    a, b = u
    if b == 0:
        return f"{a}"
    return f"{a}{'+' if b > 0 else '-'}{abs(b)}w" if a != 0 else f"{b}w"


def root_of(v, R=200):
    # small integral cube root, for display
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            if cube((a, b)) == v:
                return (a, b)
    return None


def cube_root_in_K(mu):
    """Exact cube root of mu in K, or None (search via complex roots + rational recognition)."""
    import cmath

    w = complex(-0.5, 3**0.5 / 2)
    z = float(mu[0]) + float(mu[1]) * w
    for k in range(3):
        r = cmath.exp((cmath.log(z) + 2j * cmath.pi * k) / 3)
        b = r.imag / w.imag
        a = r.real - b * w.real
        cand = (F(a).limit_denominator(10**9), F(b).limit_denominator(10**9))
        if cube(cand) == mu:
            return cand
    return None


def twist_type(rp, cp, tr):
    """Fixed cells of the index involution and their shape in the grid."""
    cells = [(i, j) for i in range(3) for j in range(3)]

    def image(c):
        i, j = c
        # transform(): h[i][j] = g[rp[i]][cp[j]], then transpose
        if tr:
            i, j = j, i
        return (rp[i], cp[j])

    fixed = [c for c in cells if image(c) == c]
    if tr:
        kind = "c: Galois swaps the two axes"
    elif len(fixed) == 3:
        kind = "a: Galois fixes one axis pointwise, swaps two lines of the other"
    elif len(fixed) == 1:
        kind = "b: Galois swaps two rows and two columns"
    else:
        kind = "identity" if len(fixed) == 9 else "other"
    return kind, fixed, image


def rational_form(g, rp, cp, tr):
    """Homothety c^3 with conj(c^3 g) = s(c^3 g) exactly, if the cocycle is a cube."""
    s = transform(g, rp, cp, tr, 0)
    mu = div(conj(g[0][0]), s[0][0])  # conj(g) = mu * s(g)
    e = cube_root_in_K(mu)  # mu = e^3, N(e) = 1, e = f/conj(f) with f = 1 + conj(e)
    if e is None:
        return mu, None
    f = add((F(1), F(0)), conj(e)) if e != (F(-1), F(0)) else (F(0), F(1)) # w - w^2 case
    # want c^3 with conj(c)^3 * mu = c^3, i.e. (c / conj c)^3 = mu: take c = f / conj(f)?? no:
    # (f / conj f) = e, so c = f works: (f/conj f)^3 = e^3 = mu.
    c3 = cube(f)
    h = [[mul(c3, x) for x in row] for row in g]
    assert all(conj(h[i][j]) == transform(h, rp, cp, tr, 0)[i][j] for i in range(3) for j in range(3))
    return mu, h


def classify(norm_bound=int(sys.argv[2]) if len(sys.argv) > 2 else 1200):
    gs = grids(norm_bound)
    classes = {}
    for g in gs:
        classes.setdefault(key(g), g)
    print(f"norm<={norm_bound}: {len(gs)} grid records, {len(classes)} classes "
          "under permutations, transpose, conjugation and K*-homothety")
    tally = {}
    for k, g in sorted(classes.items(), key=lambda kv: max(norm(x) for row in kv[1] for x in row)):
        tw = twists(g)
        st = stabilizer(g)
        gp = gaps(g)
        ratios = all(is_rational_ratio(x, gp[0]) for x in gp)
        print("class:")
        for row in g:
            print("   ", "  ".join(f"({fmt(root_of(x) or (0, 0))})^3" for x in row))
        print("    stabilizer without conj:", st if st else "trivial")
        print("    all four axial gaps proportional over Q:", ratios)
        if not tw:
            print("    not conjugation-invariant up to symmetry")
            tally["none"] = tally.get("none", 0) + 1
            continue
        for rp, cp, tr in tw:
            kind, fixed, _ = twist_type(rp, cp, tr)
            mu, h = rational_form(g, rp, cp, tr)
            tally[kind[0]] = tally.get(kind[0], 0) + 1
            print(f"    twist {kind}; fixed cells {fixed}; cocycle mu={fmt(mu)} "
                  f"{'is a cube' if h else 'NOT a cube'}")
            if h:
                print("    normalized so that conj(v) = s(v) exactly; rational cells:",
                      [fmt(h[i][j]) for i, j in fixed])
                print("    normalized gaps:", [fmt(x) for x in gaps(h)])
                print("    magic sum (any grid transversal):", fmt(add(add(h[0][0], h[1][1]), h[2][2])))
    print("tally by twist type:", tally)


# ------------------------------------------------------- real-gap search
def realgap(H=int(sys.argv[2]) if len(sys.argv) > 2 else 300):
    """Nine cubes (x+yw)^3 = R + I*w with one common I != 0, real parts an additive grid.

    I = 3xy(x-y). Rational gaps up to homothety are covered by integral roots after
    clearing denominators. The w-rotation (x,y)->(-y,x-y) fixes the cube.
    """
    groups = {}
    for x in range(-H, H + 1):
        for y in range(-H, H + 1):
            I = 3 * x * y * (x - y)
            if I == 0:
                continue
            R = x**3 + y**3 - 3 * x * y * y
            groups.setdefault(I, set()).add(R)
    sizes = sorted((len(s) for s in groups.values()), reverse=True)
    found = 0
    for I, S in groups.items():
        if len(S) < 9:
            continue
        S = sorted(S)
        Sset = set(S)
        diffs = {}
        for i, a in enumerate(S):
            for b in S[i + 1:]:
                diffs.setdefault(b - a, []).append(a)
        rich = {d: st for d, st in diffs.items() if len(st) >= 3}
        bystart = {}
        for d, st in rich.items():
            for a in st:
                bystart.setdefault(a, []).append(d)
        pairs = {}
        for a, ds in bystart.items():
            for d1, d2 in itertools.combinations(sorted(ds), 2):
                pairs.setdefault((d1, d2), []).append(a)
        for (d1, d2), st in pairs.items():
            for trio in itertools.combinations(st, 3):
                vals = {a + e for a in trio for e in (0, d1, d2)}
                if len(vals) == 9 and vals <= Sset:
                    found += 1
                    print("REAL-GAP GRID I =", I, "gaps", d1, d2, "starts", trio)
    print(f"|x|,|y|<={H}: {len(groups)} values of I, largest value sets {sizes[:8]}, {found} grids")


def realgap_elliptic(mmax=int(sys.argv[2]) if len(sys.argv) > 2 else 400, coef=int(sys.argv[3]) if len(sys.argv) > 3 else 5):
    """Rational-gap grids with common w-coefficient 3m via points of xy(x-y) = m.

    xy(x-y) = m is isomorphic to y^2 = x^3 + 16 m^2: with t = X/(4m), Y2 = Yw/(4m),
    s = (Y2 + 1)/2, lam = 1/t one has (x, y) = (lam*s, lam). Needs cypari2.
    For the highest-rank m <= mmax, combine generators with |coefficients| <= coef,
    collect real parts x^3 + y^3 - 3xy^2 and search additive 3x3 grids among them.
    """
    import cypari2

    pari = cypari2.Pari()
    pari.allocatemem(10**9)
    ranked = []
    for m in range(1, mmax + 1):
        if any(m % (p**3) == 0 for p in range(2, 8)):
            continue
        E = pari.ellinit([0, 0, 0, 0, 16 * m * m])
        r = pari.ellrank(E)
        if int(r[0]) >= 2:
            ranked.append((int(r[0]), m, E, r[3]))
    ranked.sort(key=lambda t: -t[0])
    print("m with found rank >= 2 (lower bound):", [(m, rk) for rk, m, _, _ in ranked][:20])
    total = 0
    for rk, m, E, gens in ranked[:12]:
        gens = [g for g in gens]
        S = set()
        for cs in itertools.product(range(-coef, coef + 1), repeat=len(gens)):
            P = pari.ellmul(E, gens[0], cs[0])
            for g, c in zip(gens[1:], cs[1:]):
                P = pari.elladd(E, P, pari.ellmul(E, g, c))
            if len(P) == 1:
                continue
            X, Yw = F(str(P[0])), F(str(P[1]))
            if X == 0:
                continue
            t = X / (4 * m)
            s = (Yw / (4 * m) + 1) / 2
            lam = 1 / t
            x, y = lam * s, lam
            assert x * y * (x - y) == m
            S.add(x**3 + y**3 - 3 * x * y * y)
        Sl = sorted(S)
        diffs = {}
        for i, a in enumerate(Sl):
            for b in Sl[i + 1:]:
                diffs.setdefault(b - a, []).append(a)
        bystart = {}
        for d, st in diffs.items():
            if len(st) >= 3:
                for a in st:
                    bystart.setdefault(a, []).append(d)
        grids_found = 0
        pairs = {}
        for a, ds in bystart.items():
            for d1, d2 in itertools.combinations(sorted(ds), 2):
                pairs.setdefault((d1, d2), []).append(a)
        for (d1, d2), st in pairs.items():
            for trio in itertools.combinations(st, 3):
                vals = {a + e for a in trio for e in (0, d1, d2)}
                if len(vals) == 9 and vals <= S:
                    grids_found += 1
                    print("REAL-GAP GRID m =", m, "gaps", d1, d2, "starts", trio)
        rich = sum(len(st) >= 3 for st in diffs.values())
        print(f"m={m} rank={rk}: {len(S)} real parts, {rich} gaps with >=3 starts, {grids_found} grids")
        total += grids_found
    print("total real-gap grids:", total)


def extend(norm_bound=int(sys.argv[2]) if len(sys.argv) > 2 else 1500):
    """Largest additive grids A x B of cubes containing the 3x3 records (rows/cols maximal)."""
    R = int(norm_bound**0.5) + 2
    roots = [(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1) if 0 < norm((a, b)) <= norm_bound]
    S = {cube(r) for r in roots}
    seen = {}
    for g in grids(norm_bound):
        A = {row[0] for row in g}
        B = {sub(x, g[0][0]) for x in g[0]}
        # alternate closure: all starts carrying the columns, all offsets carried by the starts
        while True:
            a0 = next(iter(A))
            A2 = {s for s in S if all(add(s, b) in S for b in B)}
            B2 = {sub(t, a0) for t in S if all(add(a, sub(t, a0)) in S for a in A)}
            if len(A2) * len(B) <= len(A) * len(B) and len(B2) * len(A) <= len(A) * len(B):
                break
            # keep the larger consistent extension
            if len(A2) >= len(B2):
                A = A2
            else:
                B = B2
        cells = frozenset(add(a, b) for a in A for b in B)
        if all(c in S for c in cells):
            seen[cells] = (len(A), len(B))
    shapes = {}
    for cells, shp in seen.items():
        shapes[tuple(sorted(shp))] = shapes.get(tuple(sorted(shp)), 0) + 1
    print(f"norm<={norm_bound}: maximal grid shapes (rows x cols: count) {shapes}")


def tbeta(bound=60):
    """Twisted SF2 check: rational c with c^3 + beta a cube in K, beta = -1584 - 720w."""
    beta = (F(-1584), F(-720))
    S = {cube((a, b)) for a in range(-bound, bound + 1) for b in range(-bound, bound + 1)}
    hits = [c for c in range(-bound, bound + 1) if c != 0 and add((F(c**3), F(0)), beta) in S]
    print(f"beta = {fmt(beta)}: c with |c| <= {bound} and c^3 + beta = r^3, |r coords| <= {bound}: {hits}")


if __name__ == "__main__":
    cmds = {"classify": classify, "realgap": realgap, "extend": extend,
            "realgap-elliptic": realgap_elliptic, "tbeta": tbeta}
    cmds[sys.argv[1]]()
