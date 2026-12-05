"""Search for 3x3 semi-magic squares of nine distinct nonzero integer cubes with signs allowed.

A cube grid is three rows (x, y, z) with a common key (y^3 - x^3, z^3 - y^3).  Table: all pairs (x, y) of nonzero
integers in [-N, N], x != y, grouped by g = y^3 - x^3.  For a gap g with at least three representations take two
of them (rows i, k); the third-column entries satisfy z_i^3 - z_k^3 = y_i^3 - y_k^3, so (z_k, z_i) is again in the
table; then every further representation l of g is tested for z_l^3 = z_i^3 - y_i^3 + y_l^3 being a cube.
Exhaustive for all nine roots in [-N, N].  Run: nice -n 19 python3 -I signed_search.py N
"""
import sys
import numpy as np
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
KMIN = int(sys.argv[2]) if len(sys.argv) > 2 else 9
v = np.array([t for t in range(-N, N + 1) if t != 0], dtype=np.int64)
X, Y = np.meshgrid(v.astype(np.int32), v.astype(np.int32), indexing='ij')
mask = Y > X                      # store only positive gaps; a global sign flip makes g1 > 0
X = X[mask]; Y = Y[mask]; del mask
G = Y.astype(np.int64)**3 - X.astype(np.int64)**3
order = np.argsort(G, kind='stable')
G = G[order]; X = X[order]; Y = Y[order]
starts = np.flatnonzero(np.r_[True, G[1:] != G[:-1]])
ends = np.r_[starts[1:], len(G)]
sizes = ends - starts
print("N", N, "pairs", len(G), "distinct gaps", len(starts), "gaps with >=3 representations", int((sizes >= 3).sum()), flush=True)

def reps(h):
    # all (zk, zi) with zi^3 - zk^3 = h; for h < 0 swap the stored representation of -h
    a = np.searchsorted(G, abs(h), 'left'); b = np.searchsorted(G, abs(h), 'right')
    return (X[a:b], Y[a:b]) if h > 0 else (Y[a:b], X[a:b])

def icbrt(n):
    if n == 0: return 0
    s = -1 if n < 0 else 1
    m = abs(n); r = round(m ** (1.0 / 3))
    for c in (r - 1, r, r + 1):
        if c >= 0 and c * c * c == m: return s * c
    return None

found = set(); two_row = 0
for a, b in zip(starts[sizes >= 3], ends[sizes >= 3]):
    xs = [int(t) for t in X[a:b]]; ys = [int(t) for t in Y[a:b]]
    n = len(xs)
    for i in range(n):
        for k in range(i + 1, n):
            h = ys[i]**3 - ys[k]**3
            if h == 0: continue
            zk_arr, zi_arr = reps(h)
            for zk, zi in zip(zk_arr.tolist(), zi_arr.tolist()):
                if zi in (xs[i], ys[i]) or zk in (xs[k], ys[k]): continue
                g2 = zi**3 - ys[i]**3
                if g2 == 0 or g2 == -int(G[a]): continue
                for l in range(k + 1, n):
                    zl = icbrt(g2 + ys[l]**3)
                    if zl is None or zl == 0 or abs(zl) > 10 * N: continue
                    rows = [(xs[i], ys[i], zi), (xs[k], ys[k], zk), (xs[l], ys[l], zl)]
                    cells = [c for r in rows for c in r]
                    if len(set(cells)) >= KMIN:
                        found.add(tuple(sorted(rows)))
print("squares of nine distinct nonzero signed cubes found:", len(found))
for rows in sorted(found, key=lambda r: max(abs(c) for row in r for c in row))[:12]:
    M = [[c**3 for c in row] for row in rows]
    # semi-magic arrangement: rows and columns of A are the transversals of M
    A = [[M[(1 + r + 2*s) % 3][(r + s) % 3] for s in range(3)] for r in range(3)]
    R = [[rows[(1 + r + 2*s) % 3][(r + s) % 3] for s in range(3)] for r in range(3)]
    sums = [sum(A[r]) for r in range(3)] + [sum(A[r][s] for r in range(3)) for s in range(3)]
    print("roots", R, "sums", sums, "positive cells", sum(c > 0 for row in R for c in row))
