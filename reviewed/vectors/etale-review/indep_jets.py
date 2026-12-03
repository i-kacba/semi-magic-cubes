"""Independent re-implementation of the section-4 jet test (referee check).

Symbolic in v (no interpolation): polynomials in v1..v4 over F_p as dicts,
truncated power series in h, roots by the binomial series, intersection
points by Newton iteration, logarithm by integrating dt/z^2.
"""
import sys
from itertools import combinations_with_replacement

p = 101
N = 4  # series precision: orders 0..3


def inv(a):
    return pow(a % p, -1, p)

# ---- polynomials in v (dict exponent-tuple -> coeff) ----
Z4 = (0, 0, 0, 0)


def padd(f, g, s=1):
    out = dict(f)
    for m, c in g.items():
        out[m] = (out.get(m, 0) + s * c) % p
        if out[m] == 0:
            del out[m]
    return out


def pmul(f, g):
    out = {}
    for m1, c1 in f.items():
        for m2, c2 in g.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            out[m] = (out.get(m, 0) + c1 * c2) % p
    return {m: c for m, c in out.items() if c}


def pconst(c):
    c %= p
    return {Z4: c} if c else {}


def pscale(f, c):
    return {m: x * c % p for m, x in f.items() if x * c % p}

# ---- truncated series with polynomial coefficients ----


def sadd(A, B, s=1):
    return [padd(a, b, s) for a, b in zip(A, B)]


def smul(A, B):
    out = [{} for _ in range(N)]
    for i in range(N):
        for j in range(N - i):
            if A[i] and B[j]:
                out[i + j] = padd(out[i + j], pmul(A[i], B[j]))
    return out


def sconst(c):
    return [pconst(c)] + [{} for _ in range(N - 1)]


def sscale(A, c):
    return [pscale(a, c) for a in A]


def sinv(A):
    a0 = A[0]
    assert set(a0) <= {Z4} and a0, 'constant term must be a nonzero number'
    c0 = inv(a0[Z4])
    out = [pconst(c0)] + [{} for _ in range(N - 1)]
    for k in range(1, N):
        acc = {}
        for j in range(1, k + 1):
            acc = padd(acc, pmul(A[j], out[k - j]))
        out[k] = pscale(acc, (-c0) % p)
    return out


def cube_root_series(c0, cell):
    """r with r^3 = cell, r(0)=c0 (a number with c0^3 = cell(0))."""
    u = smul(sadd(cell, sconst(cell[0].get(Z4, 0)), -1), sconst(inv(cell[0][Z4])))
    # (1+u)^(1/3) by binomial series
    third = inv(3)
    res = sconst(1)
    term = sconst(1)
    coeff = 1
    for k in range(1, N):
        coeff = coeff * ((third - (k - 1)) % p) % p * inv(k) % p
        term = smul(term, u)
        res = sadd(res, sscale(term, coeff))
    return sscale(res, c0)


def matrix4(x, S):
    a, b, c, d = x
    return [a, b, S - a - b, c, d, S - c - d, S - a - c, S - b - d, a + b + c + d - S]


def lin(j):
    m = [0, 0, 0, 0]
    m[j] = 1
    return {tuple(m): 1}


def lines(transposeless_pairs=True):
    out = []
    for transpose in (False, True):
        def pos(i, j):
            return 3 * j + i if transpose else 3 * i + j
        for i, k in ((0, 1), (0, 2), (1, 2)):
            out.append([(pos(i, j), pos(k, j)) for j in range(3)])
    return out


PAIRS = lines()


def affine_points(a, b, c):
    pts = []
    for t in range(p):
        z = (-(a * t + b) * inv(c)) % p
        if (t ** 3 + 1 + z ** 3) % p == 0:
            pts.append((t, z))
    return pts


def log_jets(x0, roots, points, vec1, vec2):
    """Series of the 12 elliptic logs along x = x0 + vec1 h + vec2 h^2 (vec entries are polys)."""
    zero = [{} for _ in range(4)]
    vec2 = vec2 or zero
    cells0 = [c % p for c in matrix4(x0, 1)]
    # cell(h) series: order0 const, order1 linear in vec1, order2 linear in vec2
    def lincomb(vec, k):
        # matrix4(vec,0) entry k as poly
        rows = [matrix4([1 if i == j else 0 for i in range(4)], 0) for j in range(4)]
        acc = {}
        for j in range(4):
            if rows[j][k]:
                acc = padd(acc, pscale(vec[j], rows[j][k] % p))
        return acc
    rser = []
    for k in range(9):
        cell = [pconst(cells0[k]), lincomb(vec1, k), lincomb(vec2, k)] + [{} for _ in range(N - 3)]
        r = cube_root_series(roots[k], cell)
        # check r^3 == cell
        chk = sadd(smul(smul(r, r), r), cell, -1)
        assert all(not c for c in chk), 'cube root failed'
        rser.append(r)
    logs = []
    for line, pts in zip(PAIRS, points):
        A, B, C = [smul(rser[i], rser[j]) for i, j in line]
        for t0, z0 in pts:
            t = sconst(t0)
            z = sconst(z0)
            for _ in range(3):
                F1 = sadd(sadd(smul(A, t), B), smul(C, z))
                F2 = sadd(sadd(smul(smul(t, t), t), sconst(1)), smul(smul(z, z), z))
                J11, J12 = A, C
                J21, J22 = sscale(smul(t, t), 3), sscale(smul(z, z), 3)
                det = sadd(smul(J11, J22), smul(J12, J21), -1)
                di = sinv(det)
                dt = smul(sadd(smul(J22, F1), smul(J12, F2), -1), di)
                dz = smul(sadd(smul(J11, F2), smul(J21, F1), -1), di)
                t = sadd(t, dt, -1)
                z = sadd(z, dz, -1)
            F1 = sadd(sadd(smul(A, t), B), smul(C, z))
            F2 = sadd(sadd(smul(smul(t, t), t), sconst(1)), smul(smul(z, z), z))
            assert all(not c for c in F1 + F2), 'Newton failed'
            tp = [pscale(t[k + 1], k + 1) for k in range(N - 1)] + [{}]
            integrand = smul(tp, sinv(smul(z, z)))
            I = [{}] + [pscale(integrand[k - 1], inv(k)) for k in range(1, N)]
            logs.append(I)
    return logs


def rank_mod_p(rows, ncols):
    rows = [[a % p for a in r] for r in rows]
    rank = 0
    for col in range(ncols):
        k = next((k for k in range(rank, len(rows)) if rows[k][col]), None)
        if k is None:
            continue
        rows[k], rows[rank] = rows[rank], rows[k]
        lead = inv(rows[rank][col])
        rows[rank] = [a * lead % p for a in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                f = rows[i][col]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def solve(M, rhs_polys):
    """Solve M a = rhs with M a 4x4 numeric matrix, rhs a list of polys."""
    n = 4
    aug = [[M[i][j] % p for j in range(n)] for i in range(n)]
    rhs = [dict(r) for r in rhs_polys]
    for col in range(n):
        k = next(k for k in range(col, n) if aug[k][col])
        aug[col], aug[k] = aug[k], aug[col]
        rhs[col], rhs[k] = rhs[k], rhs[col]
        lead = inv(aug[col][col])
        aug[col] = [a * lead % p for a in aug[col]]
        rhs[col] = pscale(rhs[col], lead)
        for i in range(n):
            if i != col and aug[i][col]:
                f = aug[i][col]
                aug[i] = [(a - f * b) % p for a, b in zip(aug[i], aug[col])]
                rhs[i] = padd(rhs[i], pscale(rhs[col], f), -1)
    return rhs


def monos(deg):
    out = []
    for c in combinations_with_replacement(range(4), deg):
        m = [0] * 4
        for i in c:
            m[i] += 1
        out.append(tuple(m))
    return out


def analyse(x0, roots, points, pivot=(0, 1, 2, 3), verbose=True):
    V = [lin(j) for j in range(4)]
    L1 = log_jets(x0, roots, points, V, None)
    Jm = [[L1[i][1].get(tuple(int(k == j) for k in range(4)), 0) for j in range(4)] for i in range(12)]
    trank = rank_mod_p(Jm, 4)
    Q = [L1[i][2] for i in range(12)]
    JP = [Jm[i] for i in pivot]
    if rank_mod_p(JP, 4) < 4:
        return dict(tangent_rank=trank, pivot_ok=False)
    a = solve(JP, [pscale(Q[i], p - 1) for i in pivot])
    def Jtimes(vec, i):
        acc = {}
        for j in range(4):
            acc = padd(acc, pscale(vec[j], Jm[i][j]))
        return acc
    q = [padd(Q[i], Jtimes(a, i)) for i in range(12)]
    assert all(not q[i] for i in pivot)
    L2 = log_jets(x0, roots, points, V, a)
    H = [L2[i][3] for i in range(12)]
    b = solve(JP, [pscale(H[i], p - 1) for i in pivot])
    g = [padd(H[i], Jtimes(b, i)) for i in range(12)]
    assert all(not g[i] for i in pivot)
    qs = [q[i] for i in range(12) if i not in pivot]
    gs = [g[i] for i in range(12) if i not in pivot]
    # homogeneity checks
    assert all(sum(m) == 2 for f in qs for m in f)
    assert all(sum(m) == 3 for f in gs for m in f)
    res = dict(tangent_rank=trank, pivot_ok=True)
    for deg in (2, 3, 4, 5):
        cols = monos(deg)
        idx = {m: k for k, m in enumerate(cols)}
        rows = []
        for f, d in [(f, 2) for f in qs] + [(f, 3) for f in gs]:
            if d > deg:
                continue
            for mm in monos(deg - d):
                row = [0] * len(cols)
                for m, c in f.items():
                    row[idx[tuple(x + y for x, y in zip(m, mm))]] = c
                rows.append(row)
        res['quad_only_%d' % deg] = rank_mod_p([r for r in rows[:len(qs) * len(monos(deg - 2))]], len(cols))
        res['deg%d' % deg] = (rank_mod_p(rows, len(cols)), len(cols))
    res['qs'] = qs
    res['gs'] = gs
    return res


def evalp(f, v):
    s = 0
    for m, c in f.items():
        term = c
        for e, x in zip(m, v):
            term = term * pow(x, e, p) % p
        s = (s + term) % p
    return s


def setup(x0, keep=lambda pts: pts[:2]):
    cells = [c % p for c in matrix4(x0, 1)]
    if 0 in cells:
        return None
    roots = [pow(c, (2 * p - 1) // 3, p) for c in cells]
    assert all(r ** 3 % p == c for r, c in zip(roots, cells))
    pts = []
    for line in PAIRS:
        a, b, c = [roots[i] * roots[j] % p for i, j in line]
        P = affine_points(a, b, c)
        if len(P) != 3 or any(t * z % p == 0 for t, z in P):
            return None
        pts.append(keep(sorted(P)))
    return roots, pts


if __name__ == '__main__':
    assert p % 3 == 2
    x0 = [72, 73, 82, 30]
    roots, pts = setup(x0)
    print('certificate point', x0, 'roots', roots)
    for name, keep in [('first two', lambda P: P[:2]), ('last two', lambda P: P[1:]), ('first+last', lambda P: [P[0], P[2]])]:
        roots, pts = setup(x0, keep)
        r = analyse(x0, roots, pts)
        print(name, {k: v for k, v in r.items() if k not in ('qs', 'gs')})
    # a second pivot quartet
    roots, pts = setup(x0)
    r = analyse(x0, roots, pts, pivot=(4, 5, 8, 11))
    print('pivot (4,5,8,11)', {k: v for k, v in r.items() if k not in ('qs', 'gs')})
