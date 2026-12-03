#!/usr/bin/env python3
"""Rectangle-product Mordell-Weil sieve for a nine-cube additive grid.

Fix a positive primitive taxicab rectangle  x1^3 + y1^3 = x2^3 + y2^3  and place it as

    x1  x2  s
    y2  y1  s'
    u   u'  Z

The new row (u, u') is any rational point of the column-pair curve
E_D : Y^3 - X^3 = D,  D = x2^3 - x1^3, and the new column (s, s') any rational point of the
row-pair curve E_H : Y^3 - X^3 = H,  H = y2^3 - x1^3.  Every such pair is an eight-cube grid
(signs allowed), and it is a nine-cube grid exactly when

    N(P, Q) = u^3 + s^3 - x1^3

is a rational cube.  Conversely every nine-cube grid containing the rectangle arises this way,
so for one rectangle the search space is all of E_D(Q) x E_H(Q), a two-parameter family.

For each curve the script takes a Mordell-Weil basis from PARI (ellrank on the model
B^2 = A^3 - 432 D^2, plus the two marked points of the rectangle, an independent subset,
ellsaturation at primes <= SAT_BOUND, LLL on the height pairing) and lists every point of
canonical height <= T (qfminim), with T chosen per curve to give about --points points.
The cube condition is tested modulo --primes primes p = 1 (mod 3) with numpy; a reduction
at infinity counts as a pass.  Survivors are checked exactly.  The four trivial points
(u in {x1, y2}, s in {x1, x2}) repeat a row or column and are removed before the sieve;
--control keeps them and asserts that exactly the trivial pairs survive.

Run from this folder:
    /tmp/wss-venv/bin/python -B witness_search_rectangle_product.py --max-root 2000 --shard 0/3
"""

import argparse
import json
import math
import sys
import time
from fractions import Fraction

import cypari2
import numpy as np

pari = cypari2.Pari()
pari.allocatemem(1 << 30)
pari.set_real_precision(60)

SAT_BOUND = 50
PRIME_POOL_START = 1 << 18
PRIME_LIMIT = 1 << 20


# ---------------------------------------------------------------- rectangles

def rectangles(max_root):
    """Primitive positive solutions of x1^3+y1^3 = x2^3+y2^3 with x1 < x2 < y2 < y1."""
    x = np.arange(1, max_root + 1, dtype=np.int64)
    a, b = np.meshgrid(x, x, indexing="ij")
    mask = a < b
    sums = (a ** 3 + b ** 3)[mask]
    a, b = a[mask], b[mask]
    order = np.argsort(sums, kind="stable")
    sums, a, b = sums[order], a[order], b[order]
    out = []
    start = 0
    n = len(sums)
    while start < n:
        end = start + 1
        while end < n and sums[end] == sums[start]:
            end += 1
        if end - start >= 2:
            reps = sorted((int(a[k]), int(b[k])) for k in range(start, end))
            for i in range(len(reps)):
                for j in range(i + 1, len(reps)):
                    x1, y1 = reps[i]
                    x2, y2 = reps[j]
                    if math.gcd(math.gcd(x1, y1), math.gcd(x2, y2)) == 1:
                        assert x1 < x2 < y2 < y1 and x1**3 + y1**3 == x2**3 + y2**3
                        out.append((x1, y1, x2, y2))
        start = end
    out.sort(key=lambda r: (r[1], r))
    return out


# ---------------------------------------------------------------- curves

def to_weierstrass(d, x, y):
    x, y = Fraction(x), Fraction(y)
    assert y**3 - x**3 == d
    a = 12 * d / (y - x)
    b = -36 * d * (x + y) / (y - x)
    assert b * b == a**3 - 432 * d * d
    return a, b


def from_weierstrass(d, a, b):
    return (-b - 36 * d) / (6 * a), (36 * d - b) / (6 * a)


def frac(g):
    return Fraction(int(g.numerator()), int(g.denominator()))


def pari_point(a, b):
    return pari([pari(f"{a.numerator}/{a.denominator}"), pari(f"{b.numerator}/{b.denominator}")])


def independent_subset(E, points):
    chosen = []
    for P in points:
        trial = chosen + [P]
        M = pari.ellheightmatrix(E, trial)
        det = float(pari.matdet(M))
        scale = float(pari.vecprod([M[i, i] for i in range(len(trial))]))
        if det > 1e-12 * scale:
            chosen = trial
    return chosen


def mordell_weil(d, marked):
    """Return (E, basis, gram, torsion, rank_lower, rank_upper)."""
    E = pari.ellinit([0, 0, 0, 0, -432 * d * d])
    pts = [pari_point(*to_weierstrass(d, *m)) for m in marked]
    lower, upper = 0, 10**9
    for effort in (0, 2, 3):
        rk = pari.ellrank(E, effort)
        lower, upper = max(lower, int(rk[0])), min(upper, int(rk[1]))
        pts += list(rk[3])
        indep = independent_subset(E, pts)
        if len(indep) >= upper:
            break
    if indep:
        indep = list(pari.ellsaturation(E, indep, SAT_BOUND))
        M = pari.ellheightmatrix(E, indep)
        U = pari.qflllgram(M)
        basis = []
        for j in range(len(indep)):
            P = pari([0])
            for i in range(len(indep)):
                c = int(U[i, j])
                if c:
                    P = pari.elladd(E, P, pari.ellmul(E, indep[i], c))
            basis.append(P)
        gram = pari.ellheightmatrix(E, basis)
    else:
        basis, gram = [], None
    tors = pari.elltors(E)
    torsion = [pari([0])]
    if int(tors[0]) > 1:
        gens = list(tors[2])
        assert len(gens) == 1, tors
        T = gens[0]
        for k in range(1, int(tors[0])):
            torsion.append(pari.ellmul(E, T, k))
    return E, basis, gram, torsion, max(lower, len(basis)), upper


def lattice_vectors(gram, target):
    """All nonzero integer vectors with n^T gram n <= T, both signs; T sized for ~target."""
    r = int(pari.matsize(gram)[0])
    det = float(pari.matdet(gram))
    vol = math.pi ** (r / 2) / math.gamma(r / 2 + 1)
    T = (target * math.sqrt(det) / vol) ** (2 / r)
    cap = 50 * target
    while True:
        res = pari.qfminim(gram, T, cap, 2)
        count = int(res[0])  # number of vectors counting both signs
        if count <= 2 * target or T < 1e-9:
            break
        T *= 0.8
    vecs = res[2]
    assert int(pari.matsize(vecs)[1]) * 2 == count, (count, pari.matsize(vecs))
    out = []
    for k in range(int(pari.matsize(vecs)[1])):
        v = tuple(int(vecs[i, k]) for i in range(r))
        out.append(v)
        out.append(tuple(-c for c in v))
    return out, T


# ---------------------------------------------------------------- modular arithmetic

def prime_pool():
    out = []
    p = PRIME_POOL_START + 1
    while p < PRIME_LIMIT and len(out) < 96:
        if p % 3 == 1 and all(p % q for q in range(2, int(p**0.5) + 1)):
            out.append(p)
        p += 2
    return out


POOL = prime_pool()
CUBE_TABLES = {}


def cube_table(p):
    if p not in CUBE_TABLES:
        t = np.zeros(p, dtype=bool)
        r = np.arange(p, dtype=np.int64)
        t[(r * r % p) * r % p] = True
        CUBE_TABLES[p] = t
    return CUBE_TABLES[p]


def modpow(a, e, p):
    """Elementwise a^e mod p; e and p broadcast with a, 0 < p < 2^20."""
    result = np.ones_like(a)
    base = a % p
    e = np.broadcast_to(e, a.shape).copy()
    while np.any(e):
        bit = (e & 1).astype(bool)
        result = np.where(bit, result * base % p, result)
        base = base * base % p
        e >>= 1
    return result


def ec_add(P, Q, p):
    """Add arrays of points on B^2 = A^3 + k modulo p (p broadcasts). P = (x, y, inf)."""
    x1, y1, i1 = P
    x2, y2, i2 = Q
    same = x1 == x2
    opp = same & ((y1 + y2) % p == 0)
    dbl = same & ~opp
    num = np.where(dbl, 3 * x1 * x1 % p, (y2 - y1) % p)
    den = np.where(dbl, 2 * y1 % p, (x2 - x1) % p)
    den = np.where(den == 0, 1, den)
    lam = num * modpow(den, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    inf3 = opp
    x3 = np.where(i1, x2, np.where(i2, x1, x3))
    y3 = np.where(i1, y2, np.where(i2, y1, y3))
    inf3 = np.where(i1, i2, np.where(i2, i1, inf3))
    return x3, y3, inf3


def reduce_rational(q, p):
    return q.numerator % p * pow(q.denominator % p, -1, p) % p


def curve_residues(d, basis, torsion, vectors, primes):
    """For every vector (and torsion shift) return u^3 mod p, a wildcard mask and u mod p.

    Arrays have shape (len(vectors) * len(torsion), len(primes)).
    """
    L = len(primes)
    pr = np.array(primes, dtype=np.int64)[None, :]
    r = len(basis)
    V = np.array(vectors, dtype=np.int64).reshape(len(vectors), r)
    acc = None
    for i, G in enumerate(basis):
        a, b = frac(G[0]), frac(G[1])
        gx = np.array([reduce_rational(a, p) for p in primes], dtype=np.int64)[None, :]
        gy = np.array([reduce_rational(b, p) for p in primes], dtype=np.int64)[None, :]
        K = int(np.abs(V[:, i]).max()) if len(V) else 0
        # table of k*G for k = 0..K, then negatives by y -> -y
        tx = [np.zeros((1, L), np.int64)]
        ty = [np.zeros((1, L), np.int64)]
        ti = [np.ones((1, L), bool)]
        cur = (np.zeros((1, L), np.int64), np.zeros((1, L), np.int64), np.ones((1, L), bool))
        g = (gx, gy, np.zeros((1, L), bool))
        for _ in range(K):
            cur = ec_add(cur, g, pr)
            tx.append(cur[0]); ty.append(cur[1]); ti.append(cur[2])
        tx = np.concatenate(tx); ty = np.concatenate(ty); ti = np.concatenate(ti)
        idx = np.abs(V[:, i])
        sign = np.sign(V[:, i])[:, None]
        term = (tx[idx], np.where(sign < 0, (-ty[idx]) % pr, ty[idx]), ti[idx])
        acc = term if acc is None else ec_add(acc, term, pr)
    rows = []
    for T in torsion:
        if int(pari.length(T)) == 1:
            pts = acc
        else:
            a, b = frac(T[0]), frac(T[1])
            tx = np.array([reduce_rational(a, p) for p in primes], dtype=np.int64)[None, :]
            ty = np.array([reduce_rational(b, p) for p in primes], dtype=np.int64)[None, :]
            pts = ec_add(acc, (np.broadcast_to(tx, acc[0].shape), np.broadcast_to(ty, acc[0].shape),
                               np.zeros(acc[0].shape, bool)), pr)
        rows.append(pts)
    X = np.concatenate([q[0] for q in rows])
    Y = np.concatenate([q[1] for q in rows])
    I = np.concatenate([q[2] for q in rows])
    dd = np.array([d % p for p in primes], dtype=np.int64)[None, :]
    wild = I | (X == 0)
    inv6x = modpow(np.where(wild, 1, 6 * X % pr), pr - 2, pr)
    u = (-Y - 36 * dd) % pr * inv6x % pr
    cube = u * u % pr * u % pr
    return cube, wild, u


# ---------------------------------------------------------------- the sieve

DEPTHS = (3, 5, 8, 12, 16, 20, 25, 30)


def sieve_pairs(alpha, wa, beta, wb, c, primes, first=3, chunk=400, depth=None):
    """Indices (i, j) with alpha_i + beta_j - c a cube (or a wildcard) at every prime.

    If depth is a dict, depth[k] accumulates the number of pairs passing the first k primes.
    """
    tables = [cube_table(p) for p in primes]
    pr = np.array(primes, dtype=np.int64)
    found_i, found_j = [], []
    for start in range(0, alpha.shape[0], chunk):
        a = alpha[start:start + chunk]
        w = wa[start:start + chunk]
        ok = None
        for k in range(first):
            val = (a[:, k, None] + beta[None, :, k] - c[k]) % pr[k]
            m = tables[k][val] | w[:, k, None] | wb[None, :, k]
            ok = m if ok is None else ok & m
        ii, jj = np.nonzero(ok)
        if depth is not None:
            depth[first] = depth.get(first, 0) + len(ii)
        for k in range(first, len(primes)):
            if len(ii) == 0:
                break
            val = (a[ii, k] + beta[jj, k] - c[k]) % pr[k]
            m = tables[k][val] | w[ii, k] | wb[jj, k]
            ii, jj = ii[m], jj[m]
            if depth is not None and k + 1 in DEPTHS:
                depth[k + 1] = depth.get(k + 1, 0) + len(ii)
        found_i.extend((ii + start).tolist())
        found_j.extend(jj.tolist())
    return found_i, found_j


def exact_point(E, basis, torsion, vector, t):
    P = pari([0])
    for G, n in zip(basis, vector):
        if n:
            P = pari.elladd(E, P, pari.ellmul(E, G, n))
    if int(pari.length(torsion[t])) > 1:
        P = pari.elladd(E, P, torsion[t])
    return P


def cube_root(q):
    if q == 0:
        return Fraction(0)
    sign = -1 if q < 0 else 1
    q = abs(q)
    out = []
    for n in (q.numerator, q.denominator):
        r = int(pari.sqrtnint(n, 3))
        if r**3 != n:
            return None
        out.append(r)
    return sign * Fraction(out[0], out[1])


def orient(pair, gap):
    """Return the pair as (X, Y) with Y^3 - X^3 = gap, or None."""
    a, b = pair
    for X, Y in ((a, b), (b, a), (-b, -a), (-a, -b)):
        if Y**3 - X**3 == gap:
            return X, Y
    return None


def process(rect, args, primes_pool, extra=()):
    x1, y1, x2, y2 = rect
    D = x2**3 - x1**3
    H = y2**3 - x1**3
    t0 = time.time()
    markD = [(x1, x2), (y2, y1)] + [o for o in (orient(e, D) for e in extra) if o]
    markH = [(x1, y2), (x2, y1)] + [o for o in (orient(e, H) for e in extra) if o]
    ED, BD, GD, TD, rD, RD = mordell_weil(D, markD)
    EH, BH, GH, TH, rH, RH = mordell_weil(H, markH)
    record = {"rect": rect, "D": D, "H": H, "rankD": [rD, RD], "rankH": [rH, RH],
              "torsD": len(TD), "torsH": len(TH), "marked": [len(markD), len(markH)]}
    if not BD or not BH:
        record["skip"] = "no free points"
        return record, []
    vD, TmaxD = lattice_vectors(GD, args.points)
    vH, TmaxH = lattice_vectors(GH, args.points)
    record.update(hmaxD=round(TmaxD, 3), hmaxH=round(TmaxH, 3))
    bad = 6 * D * H * x1
    for B in BD + BH:
        for c in B:
            bad *= int(frac(c).denominator)
    primes = [p for p in primes_pool if bad % p][: args.primes]
    assert len(primes) == args.primes
    t1 = time.time()
    alpha, wa, uD = curve_residues(D, BD, TD, vD, primes)
    beta, wb, uH = curve_residues(H, BH, TH, vH, primes)
    pr = np.array(primes, dtype=np.int64)
    keepD = np.ones(alpha.shape[0], bool)
    keepH = np.ones(beta.shape[0], bool)
    trivial = {"D": [], "H": []}
    for name, u, w, keep, values in (("D", uD, wa, keepD, (x1, y2)), ("H", uH, wb, keepH, (x1, x2))):
        for v in values:
            vv = np.array([v % p for p in primes], dtype=np.int64)[None, :]
            hit = np.all((u == vv) | w, axis=1) & ~np.all(w, axis=1)
            trivial[name].append(int(hit.sum()))
            if not args.control:
                keep &= ~hit
    record["trivial"] = trivial
    iD = np.nonzero(keepD)[0]
    iH = np.nonzero(keepH)[0]
    c = np.array([x1**3 % p for p in primes], dtype=np.int64)
    depth = {}
    si, sj = sieve_pairs(alpha[iD], wa[iD], beta[iH], wb[iH], c, primes, depth=depth)
    t2 = time.time()
    record.update(nD=int(len(iD)), nH=int(len(iH)), pairs=int(len(iD)) * int(len(iH)),
                  survivors=len(si), depth=[depth.get(k, 0) for k in DEPTHS],
                  t_pari=round(t1 - t0, 2), t_sieve=round(t2 - t1, 2))
    hits = []
    nvD, nvH = len(vD), len(vH)
    if args.control:
        # Trivial points: rows u in {x1, y2}, columns s in {x1, x2}.  Every pair containing one
        # must survive, and nothing else may.
        trivD = np.zeros(alpha.shape[0], bool)
        trivH = np.zeros(beta.shape[0], bool)
        for u, w, triv, values in ((uD, wa, trivD, (x1, y2)), (uH, wb, trivH, (x1, x2))):
            for v in values:
                vv = np.array([v % p for p in primes], dtype=np.int64)[None, :]
                triv |= np.all((u == vv) | w, axis=1) & ~np.all(w, axis=1)
        si_a, sj_a = np.array(si, dtype=np.int64), np.array(sj, dtype=np.int64)
        surv_triv = trivD[si_a] | trivH[sj_a]
        expected = int(trivD.sum()) * beta.shape[0] + alpha.shape[0] * int(trivH.sum()) \
            - int(trivD.sum()) * int(trivH.sum())
        record["control"] = {"trivial_survivors": int(surv_triv.sum()), "expected": expected,
                             "nontrivial_survivors": int((~surv_triv).sum())}
        order = np.argsort(surv_triv, kind="stable")  # nontrivial first
        si, sj = si_a[order].tolist(), sj_a[order].tolist()
    checked = 0
    for a, b in zip(si, sj):
        ia, ib = int(iD[a]), int(iH[b])
        if args.control and checked >= args.control_exact:
            break
        checked += 1
        P = exact_point(ED, BD, TD, vD[ia % nvD], ia // nvD)
        Q = exact_point(EH, BH, TH, vH[ib % nvH], ib // nvH)
        if int(pari.length(P)) == 1 or int(pari.length(Q)) == 1 or P[0] == 0 or Q[0] == 0:
            hits.append({"kind": "infinite", "P": str(P), "Q": str(Q)})
            continue
        u, u2 = from_weierstrass(D, frac(P[0]), frac(P[1]))
        s, s2 = from_weierstrass(H, frac(Q[0]), frac(Q[1]))
        N = u**3 + s**3 - x1**3
        Z = cube_root(N)
        hits.append({"kind": "cube" if Z is not None else "noncube", "u": str(u), "u2": str(u2),
                     "s": str(s), "s2": str(s2), "Z": str(Z)})
        if Z is not None and not args.control:
            grid = [[Fraction(x1), Fraction(x2), s], [Fraction(y2), Fraction(y1), s2], [u, u2, Z]]
            cubes = [v**3 for row in grid for v in row]
            assert all(grid[i][j]**3 + grid[0][0]**3 == grid[i][0]**3 + grid[0][j]**3
                       for i in range(3) for j in range(3))
            hits[-1]["distinct"] = len(set(cubes)) == 9
            hits[-1]["positive"] = all(v > 0 for row in grid for v in row)
            print("ALERT nine-cube grid", rect, grid, file=sys.stderr, flush=True)
    return record, hits


def canonical_rectangle(a, b, c, d):
    """[[a, b], [c, d]] with a^3 + d^3 = b^3 + c^3 -> primitive (x1, y1, x2, y2) and its scale."""
    assert a**3 + d**3 == b**3 + c**3
    first, second = sorted([tuple(sorted((a, d))), tuple(sorted((b, c)))])
    x1, y1 = first
    x2, y2 = second
    g = math.gcd(math.gcd(x1, y1), math.gcd(x2, y2))
    rect = (x1 // g, y1 // g, x2 // g, y2 // g)
    assert rect[0] < rect[2] < rect[3] < rect[1]
    return rect, g


def seed_rectangles(path, skip_max_root):
    """Rectangles inside the integer two-row seeds, each with the seed's third column."""
    from complete import cube_root_floor, triples
    seen = {}
    with open(path) as handle:
        for line in handle:
            p, q = map(int, line.split())
            rows = [tuple(cube_root_floor(v) for v in t) for t in triples(p, q)]
            for r0 in range(len(rows)):
                for r1 in range(r0 + 1, len(rows)):
                    A, B = rows[r0], rows[r1]
                    for j, k in ((0, 1), (0, 2), (1, 2)):
                        m = 3 - j - k
                        rect, g = canonical_rectangle(A[j], A[k], B[j], B[k])
                        if rect[1] <= skip_max_root:
                            continue
                        extra = (Fraction(A[m], g), Fraction(B[m], g))
                        seen.setdefault(rect, set()).add(extra)
    return sorted(seen.items(), key=lambda kv: (kv[0][1], kv[0]))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", help="gap-pair file such as seeds-20000.txt")
    ap.add_argument("--skip-max-root", type=int, default=0,
                    help="with --seeds, skip rectangles whose largest root is at most this")
    ap.add_argument("--max-root", type=int, default=2000)
    ap.add_argument("--min-root", type=int, default=0, help="skip rectangles with y1 <= this")
    ap.add_argument("--points", type=int, default=1200, help="target points per curve up to sign")
    ap.add_argument("--primes", type=int, default=40)
    ap.add_argument("--shard", default="0/1")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--control", action="store_true")
    ap.add_argument("--control-exact", type=int, default=60)
    ap.add_argument("--out", default="-")
    ap.add_argument("--exclude-jsonl", nargs="*", default=[],
                    help="skip rectangles already recorded in these output files (resume)")
    args = ap.parse_args()
    k, m = map(int, args.shard.split("/"))
    if args.seeds:
        jobs = [(rect, sorted(extra)) for rect, extra in seed_rectangles(args.seeds, args.skip_max_root)]
    else:
        jobs = [(r, []) for r in rectangles(args.max_root) if r[1] > args.min_root]
    done = set()
    for path in args.exclude_jsonl:
        with open(path) as handle:
            done.update(tuple(json.loads(line)["rect"]) for line in handle if line.strip())
    jobs = [job for job in jobs if job[0] not in done]
    jobs = jobs[k::m]
    if args.limit:
        jobs = jobs[: args.limit]
    out = sys.stdout if args.out == "-" else open(args.out, "a")
    for rect, extra in jobs:
        record, hits = process(rect, args, POOL, extra)
        record["hits"] = hits
        if extra:
            record["extra"] = [[str(a), str(b)] for a, b in extra]
        print(json.dumps(record), file=out, flush=True)


if __name__ == "__main__":
    main()
