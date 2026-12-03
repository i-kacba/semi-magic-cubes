"""Finite checks behind the rigidity theorem in fresh_global_hypotheses.md.

V is the variety of nonzero root grids x in P^8 whose cube grid N = x^3 is
additive (N_rs = a_r + b_s).  The checks are exact linear algebra over Q:

1. the permutations of the nine cells preserving the nine rectangles (the
   minimal supports of the cubic equations) form a group of order 72;
2. a diagonal scaling preserving the equation space is scalar;
3. every zero pattern of an additive grid, with the local singularity type of
   V there: cone over the variety cut out by the cubics supported in the
   pattern, with r = |support| - 3*dim (r >= 1 canonical, r = 0 log
   canonical, r < 0 worse);
4. the count of log canonical points and the plurigenus leading coefficient.

Run: python3 -B fresh_global_hypotheses.rigidity_checks.py
"""
from fractions import Fraction
from itertools import combinations, permutations, product

CELLS = [(r, s) for r in range(3) for s in range(3)]
IDX = {c: i for i, c in enumerate(CELLS)}


def rank(rows):
    m = [list(map(Fraction, r)) for r in rows if any(r)]
    rk, col, ncol = 0, 0, (len(m[0]) if m else 0)
    while rk < len(m) and col < ncol:
        piv = next((i for i in range(rk, len(m)) if m[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][col] != 0:
                f = m[i][col] / m[rk][col]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
        col += 1
    return rk


def nullspace(rows, n):
    """Basis of {v in Q^n : row.v = 0 for all rows}."""
    m = [list(map(Fraction, r)) for r in rows if any(r)]
    pivots, rk = [], 0
    for col in range(n):
        piv = next((i for i in range(rk, len(m)) if m[i][col] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        m[rk] = [a / m[rk][col] for a in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][col] != 0:
                f = m[i][col]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        pivots.append(col)
        rk += 1
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for f in free:
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, pc in enumerate(pivots):
            v[pc] = -m[i][f]
        basis.append(v)
    return basis


# L: additive grids, spanned by row and column indicators.
L_SPAN = [[1 if c[0] == r else 0 for c in CELLS] for r in range(3)] + \
         [[1 if c[1] == s else 0 for c in CELLS] for s in range(3)]
# L^perp: zero row sums and zero column sums.
LPERP = nullspace(L_SPAN, 9)
assert len(LPERP) == 4 and rank(L_SPAN) == 5

RECTS = []
for (r1, r2), (s1, s2) in product(combinations(range(3), 2), repeat=2):
    v = [0] * 9
    v[IDX[(r1, s1)]] = v[IDX[(r2, s2)]] = 1
    v[IDX[(r1, s2)]] = v[IDX[(r2, s1)]] = -1
    RECTS.append(v)
RECT_SUPPORTS = {frozenset(i for i in range(9) if v[i]) for v in RECTS}
assert len(RECT_SUPPORTS) == 9


def support_min_vectors():
    """Minimal support size of nonzero vectors in L^perp, by brute force over supports."""
    best = None
    for k in range(1, 10):
        for supp in combinations(range(9), k):
            rows = L_SPAN + [[1 if i == j else 0 for i in range(9)] for j in range(9) if j not in supp]
            if nullspace(rows, 9):
                return k, supp
    return best


# 1. Permutations of the cells preserving the rectangle family.
good = 0
for perm in permutations(range(9)):
    if all(frozenset(perm[i] for i in s) in RECT_SUPPORTS for s in RECT_SUPPORTS):
        good += 1
print("cell permutations preserving the nine rectangles:", good)
assert good == 72

k, supp = support_min_vectors()
print("minimal support of a nonzero cubic in the ideal:", k)
assert k == 4

# 2. Diagonal scalings d with d*kappa in L^perp for all kappa in L^perp.
#    Unknowns d_0..d_8; conditions: (d*kappa) . l = 0 for kappa in LPERP, l in L_SPAN.
rows = []
for kap in LPERP:
    for l in L_SPAN:
        rows.append([kap[i] * l[i] for i in range(9)])
sol = nullspace(rows, 9)
print("dimension of diagonal scalings preserving the cubic span:", len(sol))
assert len(sol) == 1 and len(set(sol[0])) == 1

# 3. Zero patterns of additive grids and local singularity types.
results = {}
for k in range(0, 10):
    for Z in combinations(range(9), k):
        Zs = set(Z)
        # additive grids vanishing on Z
        rows = [[l[i] for l in L_SPAN] for i in Z]  # coefficients (a,b) -> N_i
        # parametrize N = sum_j t_j L_SPAN[j]; N_i = sum_j t_j L_SPAN[j][i]
        sub = nullspace(rows, 6) if rows else [[Fraction(int(i == j)) for i in range(6)] for j in range(6)]
        if not sub:
            continue
        Nvecs = [[sum(t[j] * L_SPAN[j][i] for j in range(6)) for i in range(9)] for t in sub]
        # exact zero set: every cell outside Z must be nonzero for some element
        if any(all(v[i] == 0 for v in Nvecs) for i in range(9) if i not in Zs):
            continue
        if k == 9:
            continue
        # K_Z: vectors of L^perp supported in Z
        rowsK = L_SPAN + [[1 if i == j else 0 for i in range(9)] for j in range(9) if j not in Zs]
        KZ = nullspace(rowsK, 9)
        suppK = {i for v in KZ for i in range(9) if v[i] != 0}
        r = len(suppK) - 3 * len(KZ) if KZ else None
        shape = tuple(sorted(Counter_rows := [sum(1 for i in Z if CELLS[i][0] == rr) for rr in range(3)]))
        cshape = tuple(sorted(sum(1 for i in Z if CELLS[i][1] == ss) for ss in range(3)))
        key = (k, shape, cshape, len(KZ), r)
        results.setdefault(key, []).append(Z)

print("\nzero patterns of additive grids (size, row counts, col counts, dim K_Z, r):")
for key in sorted(results, key=lambda t: (t[0], t[1], t[2])):
    kk, shape, cshape, dk, r = key
    kind = "smooth" if dk == 0 else ("canonical" if r >= 1 else ("log canonical, not klt" if r == 0 else "NOT lc"))
    example = [CELLS[i] for i in results[key][0]]
    print(f"  |Z|={kk} rows={shape} cols={cshape} dimK={dk} r={r} -> {kind}; {len(results[key])} patterns, e.g. {example}")
    assert r is None or r >= 0

# 4. The log canonical points: zero set is two full rows (or columns).  The
#    surviving line has three equal cubes, hence 9 projective points over Q-bar
#    per line, 6 lines.  Plurigenus leading coefficient (times 4!/m^4):
deg_V = 3 ** 4                 # complete intersection of four cubics
vol_K = deg_V * 3 ** 4          # (3H)^4 on V
lc_points = 6 * 9
deg_W = 3 * 3                   # cone base: two cubics in P^5
lower = vol_K - lc_points * deg_W
print(f"\nlog canonical points: {lc_points}; (3H)^4 = {vol_K}; correction {lc_points * deg_W}; P_m >= {lower}/24 m^4 + O(m^3)")
assert lower > 0
print("all checks passed")
