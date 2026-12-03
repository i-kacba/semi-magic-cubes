"""Checks for magic_literature_transfer.md.

  python3 -B magic_literature_transfer.py supports      # exact linear algebra, no dependencies
  python3 -B magic_literature_transfer.py ap            # three-cell AP conditions on the grid
  python3 -B magic_literature_transfer.py identity      # defect vector = tangent point
  python3 -B magic_literature_transfer.py eisenstein 400  # grids of cubes in Z[w], norm <= 400
  /tmp/mltvenv/bin/python -B magic_literature_transfer.py ranks   # needs cypari2 (PARI 2.19)

`supports` lists, for several linear families of n-by-n squares, the smallest
sets of cells carrying a linear relation that every member satisfies, and
prints all such relations on three cells. A three-cell relation is what the
magic-square proof uses: it turns three cubes into a diagonal plane cubic.

`ranks` treats a fixed gap ratio lambda = m/n (equivalently a fixed ratio of two
same-family transversal defects). One triple of cubes with that ratio is a
rational point on (m-n)X^3 - mY^3 + nZ^3 = 0, whose Jacobian is
x^3 + y^3 = m*n*(m-n). It prints the Mordell-Weil rank information.
"""
import itertools
import math
import sys
from fractions import Fraction


# ---------------------------------------------------------------- linear algebra
def nullspace(rows, ncols):
    """Basis of {v : row.v = 0 for all rows}, exact over Q."""
    m = [list(map(Fraction, r)) for r in rows]
    pivots, r = [], 0
    for c in range(ncols):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        inv = 1 / m[r][c]
        m[r] = [x * inv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for f in free:
        v = [Fraction(0)] * ncols
        v[f] = Fraction(1)
        for i, c in enumerate(pivots):
            v[c] = -m[i][f]
        basis.append(v)
    return basis


def rank(vectors):
    if not vectors:
        return 0
    return len(vectors[0]) - len(nullspace(vectors, len(vectors[0])))


def family(n, diagonals, extra=()):
    """Basis of squares with equal row/column sums (and listed diagonals) as cell vectors.

    Variables: the n*n cells and the common sum t (last coordinate)."""
    cells = n * n
    eqs = []
    for i in range(n):
        row = [0] * (cells + 1)
        col = [0] * (cells + 1)
        for j in range(n):
            row[i * n + j] = 1
            col[j * n + i] = 1
        row[-1] = col[-1] = -1
        eqs += [row, col]
    if diagonals >= 1:
        d = [0] * (cells + 1)
        for i in range(n):
            d[i * n + i] = 1
        d[-1] = -1
        eqs.append(d)
    if diagonals >= 2:
        d = [0] * (cells + 1)
        for i in range(n):
            d[i * n + (n - 1 - i)] = 1
        d[-1] = -1
        eqs.append(d)
    eqs += list(extra)
    return [v[:cells] for v in nullspace(eqs, cells + 1)]


def relations_on(basis, support):
    """Linear relations (coefficient vectors on `support`) valid on the whole family."""
    cols = [[v[c] for v in basis] for c in support]  # one row per cell
    # relations c with sum_k c_k * cols[k] = 0  <=>  nullspace of the transpose
    return nullspace(list(map(list, zip(*cols))), len(support))


def minimal_supports(basis, n, kmax):
    out = {}
    for k in range(2, kmax + 1):
        found = []
        for s in itertools.combinations(range(n * n), k):
            rels = relations_on(basis, s)
            if rels and all(r[i] != 0 for r in rels[:1] for i in range(k)):
                found.append((s, rels[0]))
        if found:
            out[k] = found
            break
    return out


def show_rel(n, s, rel):
    den = math.lcm(*(x.denominator for x in rel))
    ints = [int(x * den) for x in rel]
    g = math.gcd(*ints)
    ints = [x // g for x in ints]
    if ints[0] < 0:
        ints = [-x for x in ints]
    return " + ".join(f"{c}*m[{c_ // n}][{c_ % n}]" for c, c_ in zip(ints, s)) + " = 0"


def supports():
    cases = [
        ("3x3 semi-magic", 3, 0),
        ("3x3 semi-magic + main diagonal", 3, 1),
        ("3x3 magic", 3, 2),
        ("4x4 semi-magic", 4, 0),
        ("4x4 magic", 4, 2),
        ("5x5 magic", 5, 2),
    ]
    for name, n, diags in cases:
        basis = family(n, diags)
        ms = minimal_supports(basis, n, 4)
        if not ms:
            print(f"{name}: dim {len(basis)}, no relation on <= 4 cells")
            continue
        k, found = next(iter(ms.items()))
        print(f"{name}: dim {len(basis)}, smallest relation support {k}, {len(found)} supports")
        if k == 3:
            for s, rel in found:
                print("   ", show_rel(n, s, rel))
    # Grid coordinates: v[i][j] = A_i + B_j. Check that every 4-cell relation of
    # the 3x3 additive grid is a rectangle relation.
    basis = []
    for k in range(6):
        v = [Fraction(0)] * 9
        for i in range(3):
            for j in range(3):
                v[3 * i + j] = Fraction(int(k == i) + int(k == 3 + j))
        basis.append(v)
    four = minimal_supports(basis, 3, 4).get(4, [])
    rect = all(
        len({c // 3 for c in s}) == 2 and len({c % 3 for c in s}) == 2 for s, _ in four
    )
    print(f"additive 3x3 grid: {len(four)} four-cell relations, all rectangles: {rect}")


# ---------------------------------------------------------------- gap-ratio curves
def cube_free(N):
    s = 1 if N > 0 else -1
    N = abs(N)
    out, p = 1, 2
    while p * p <= N:
        e = 0
        while N % p == 0:
            N //= p
            e += 1
        out *= p ** (e % 3)
        p += 1
    return s * out * N


def ranks(mmax=12):
    import cypari2

    pari = cypari2.Pari()
    pari.allocatemem(10**9)
    print("lambda=m/n  N=cubefree(mn(m-n))  ellrank[lo,hi]  analytic_rank  L^(r)(1)/r!")
    for m in range(2, mmax + 1):
        for n in range(1, m):
            if math.gcd(m, n) != 1:
                continue
            N = cube_free(m * n * (m - n))
            E = pari.ellinit([0, 0, 0, 0, -432 * N * N])
            lo, hi = (int(x) for x in pari.ellrank(E)[:2])
            ar = pari.ellanalyticrank(E)
            # Sanity: the plane cubic and the Jacobian have equal point counts mod p.
            for p in (5, 11, 17, 23, 29, 41, 47, 53):
                if (6 * m * n * (m - n)) % p == 0:
                    continue
                cnt = 0
                for X, Y, Z in ((1, y, z) for y in range(p) for z in range(p)):
                    cnt += ((m - n) * X**3 - m * Y**3 + n * Z**3) % p == 0
                for Y, Z in ((1, z) for z in range(p)):
                    cnt += (-m * Y**3 + n * Z**3) % p == 0
                cnt += n % p == 0
                assert cnt == p + 1 - int(pari.ellap(E, p)), (m, n, p)
            print(f"{m}/{n:<3} N={N:<6} [{lo},{hi}]  {int(ar[0])}  {float(ar[1]):.6f}")


def identity():
    """The defect vector is the tangent point of (1:1:1) on the gap-ratio cubic.

    For gaps P,Q the defects (-(P+Q), 2P-Q, 2Q-P) satisfy
    P*(Z^3 - X^3) = Q*(Y^3 - X^3). Both sides have degree at most 4 in each of
    P,Q, so vanishing on a 5x5 grid of integer points proves the identity.
    """
    for P in range(1, 6):
        for Q in range(1, 6):
            X, Y, Z = -(P + Q), 2 * P - Q, 2 * Q - P
            assert P * (Z**3 - X**3) == Q * (Y**3 - X**3)
    # Tangent residual of (1:1:1) on aX^3+bY^3+cZ^3=0 with a+b+c=0 is (b-c : c-a : a-b);
    # with (a,b,c) = (m-n, -m, n) this is (-(m+n) : 2n-m : 2m-n). It equals (1:1:1)
    # only if a=b=c, impossible with a+b+c=0 and abc != 0.
    for m in range(2, 60):
        for n in range(1, m):
            a, b, c = m - n, -m, n
            T = (b - c, c - a, a - b)
            assert T == (-(m + n), 2 * n - m, 2 * m - n)
            assert a * T[0] ** 3 + b * T[1] ** 3 + c * T[2] ** 3 == 0
    # mn(m-n) is a cube or twice a cube (mod cubes) only for m/n = 2 when m>n>0.
    hits = [
        (m, n)
        for m in range(2, 400)
        for n in range(1, m)
        if math.gcd(m, n) == 1 and abs(cube_free(m * n * (m - n))) in (1, 2)
    ]
    print("defect identity and tangent point verified; m/n with N in {1,2} mod cubes:", hits)


def ap_types():
    """Every three-cell AP condition 2*v_x = v_y + v_z on the additive grid A_i + B_j.

    Prints one representative per orbit of row permutations, column permutations
    and transposition, as the induced linear condition r.A + s.B = 0 (r, s zero-sum).
    """
    cells = [(i, j) for i in range(3) for j in range(3)]

    def form(x, y, z):
        r, s = [0, 0, 0], [0, 0, 0]
        for (i, j), c in ((x, 2), (y, -1), (z, -1)):
            r[i] += c
            s[j] += c
        return tuple(r), tuple(s)

    def canon(x, y, z):
        best = None
        for pr in itertools.permutations(range(3)):
            for pc in itertools.permutations(range(3)):
                for tr in (False, True):
                    def f(c):
                        i, j = pr[c[0]], pc[c[1]]
                        return (j, i) if tr else (i, j)
                    key = (f(x), tuple(sorted((f(y), f(z)))))
                    best = key if best is None or key < best else best
        return best

    orbits = {}
    for x in cells:
        for y, z in itertools.combinations([c for c in cells if c != x], 2):
            orbits.setdefault(canon(x, y, z), []).append((x, y, z))
    print(f"{sum(map(len, orbits.values()))} AP conditions in {len(orbits)} symmetry types")
    for key, members in sorted(orbits.items()):
        x, (y, z) = key
        r, s = form(x, y, z)
        print(f"  middle {x}, ends {y},{z}: r={r} s={s}  ({len(members)} conditions)")


def eisenstein(norm_bound=int(sys.argv[2]) if len(sys.argv) > 2 else 400):
    """Additive 3x3 grids of nine distinct cubes of Eisenstein integers of norm <= bound.

    x = a + b*w with w^2 = -1 - w. A grid is three starts t with t, t+p, t+q all cubes
    for one unordered pair of distinct nonzero gaps p, q (README equivalence; it holds
    over any field). The progression lemma holds over Q(w) (Monsky, Thm 1.3).
    """
    def mul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])

    roots = [
        (a, b)
        for a in range(-40, 41)
        for b in range(-40, 41)
        if a * a - a * b + b * b <= norm_bound
    ]
    cubes = sorted({mul(mul(r, r), r) for r in roots})
    cube_set = set(cubes)
    by_gap = {}
    for s in cubes:
        for t in cubes:
            if s != t:
                by_gap.setdefault((t[0] - s[0], t[1] - s[1]), []).append(s)
    rich = {d for d, starts in by_gap.items() if len(starts) >= 3}
    pairs = {}
    for d in rich:
        for s in by_gap[d]:
            pairs.setdefault(s, []).append(d)
    groups = {}
    for s, ds in pairs.items():
        for d1, d2 in itertools.combinations(sorted(ds), 2):
            groups.setdefault((d1, d2), []).append(s)
    found = 0
    for (d1, d2), starts in groups.items():
        for trio in itertools.combinations(starts, 3):
            vals = {(s[0] + e[0], s[1] + e[1]) for s in trio for e in ((0, 0), d1, d2)}
            if len(vals) == 9 and vals <= cube_set:
                found += 1
                print("WITNESS gaps", d1, d2, "starts", trio)
    print(
        f"norm<={norm_bound}: {len(cubes)} cube values, {len(rich)} gaps with >=3 starts, "
        f"{sum(len(v) >= 3 for v in groups.values())} gap pairs at >=3 starts, {found} grids"
    )


if __name__ == "__main__":
    cmds = {
        "supports": supports,
        "ranks": ranks,
        "identity": identity,
        "ap": ap_types,
        "eisenstein": eisenstein,
    }
    cmds[sys.argv[1]]()
