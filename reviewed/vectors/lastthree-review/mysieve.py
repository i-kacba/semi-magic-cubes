"""Referee's independent cell sieve (numpy), written without reference to local.cpp.

Usage: python3 -B mysieve.py d off [--noinert] [--bound N] [--extra p1,p2,...] [--brute P]

For each good prime p the local list is built from
  * every (a,b,c) in F_p^3 with (a^3+b^3-c^3)^2-4a^3b^3 = d   (full (a,b) grid, no symmetry reduction),
  * (O,S,-[z]S), S in H nonzero, z^3=1,
  * (O,O,O) unless the cubic field polynomial has no root mod p (switch off with --noinert).
Candidates are ordered triples of index pairs (i,j) mod m for the basis A,B; a candidate passes at p
when its three cosets modulo m<A,B> occur (in some order) in the local list.
Prime schedule: every good prime 5 <= p <= bound in increasing order, plus --extra.
"""
import sys
from itertools import product
import numpy as np

BASIS = {68: ((-8, 1, 24, 1), (16, 1, 72, 1)),
         181: ((12, 1, 68, 1), (220, 9, 3572, 27)),
         199: ((249, 4, 3955, 8), (2041, 225, 211589, 3375)),
         # control class: basis filled in by controls (see control_m23.py)
         }
FIELD = {68: (1, 0, -6, -10), 181: (1, -1, 2, -5), 199: (1, -1, 13, 3)}


class Curve:
    def __init__(self, p, d):
        self.p = p
        self.k = 16 * d % p
        self.d = d % p

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)

    def mul(self, P, n):
        R = None
        while n:
            if n & 1:
                R = self.add(R, P)
            P = self.add(P, P)
            n >>= 1
        return R

    def red(self, q):
        xn, xd, yn, yd = q
        p = self.p
        if xd % p == 0:
            return None
        P = (xn * pow(xd, -1, p) % p, yn * pow(yd, -1, p) % p)
        assert (P[1] * P[1] - P[0] ** 3 - self.k) % p == 0
        return P


def local_data(p, d, m, basis, field, inert_rule=True, brute=False):
    """Return (lab_of_index[m*m], set of encoded sorted label triples, number of cosets)."""
    E = Curve(p, d)
    A, B = E.red(basis[0]), E.red(basis[1])
    # subgroup H = <A,B>
    cyc = [None]
    T = A
    while T is not None:
        cyc.append(T)
        T = E.add(T, A)
    H = set(cyc)
    U = B
    while U not in H:
        for T in cyc:
            H.add(E.add(T, U))
        U = E.add(U, B)
    mH = {E.mul(T, m) for T in H}
    label = {}
    count = 0
    for T in sorted(H, key=lambda t: (-1, -1) if t is None else t):
        if T in label:
            continue
        for U in mH:
            label[E.add(T, U)] = count
        count += 1
    assert len(label) == len(H) and count * len(mH) == len(H)
    # index map
    lab = np.empty(m * m, dtype=np.int64)
    rowA = None
    for i in range(m):
        cur = rowA
        for j in range(m):
            lab[i * m + j] = label[cur]
            cur = E.add(cur, B)
        rowA = E.add(rowA, A)
    if count == 1:
        return lab, None, 1
    enc = set()

    def put(a, b, c):
        t = sorted((a, b, c))
        enc.add((t[0] * count + t[1]) * count + t[2])

    L0 = label[None]
    # three poles
    a3, a2, a1, a0 = field
    nroots = sum(1 for r in range(p) if (a3 * r ** 3 + a2 * r * r + a1 * r + a0) % p == 0)
    if nroots or not inert_rule:
        put(L0, L0, L0)
    # one pole
    zetas = [z for z in range(1, p) if pow(z, 3, p) == 1]
    for S in H:
        if S is None:
            continue
        for z in zetas:
            Q = (z * S[0] % p, -S[1] % p)
            if Q in label:
                put(L0, label[S], label[Q])
    # ordinary
    labtab = np.full((p, p), -1, dtype=np.int64)
    for T, l in label.items():
        if T is not None:
            labtab[T[0], T[1]] = l
    ar = np.arange(p, dtype=np.int64)
    cube = ar * ar % p * ar % p
    dd = d % p
    if brute:
        # all p^3 triples, no solving
        res = []
        for a in range(p):
            Aa = int(cube[a])
            Bb = cube[:, None]
            Cc = cube[None, :]
            D = ((Aa + Bb - Cc) ** 2 - 4 * Aa * Bb) % p
            bi, ci = np.nonzero(D == dd)
            Bv = cube[bi]
            Cv = cube[ci]
            la = labtab[4 * bi * ci % p, 4 * (Aa - Bv - Cv) % p]
            lb = labtab[4 * a * ci % p, 4 * (Bv - Aa - Cv) % p]
            lc = labtab[4 * a * bi % p, 4 * (Cv - Aa - Bv) % p]
            ok = (la >= 0) & (lb >= 0) & (lc >= 0)
            tri = np.sort(np.stack([la[ok], lb[ok], lc[ok]], axis=1), axis=1)
            res.append(np.unique((tri[:, 0] * count + tri[:, 1]) * count + tri[:, 2]))
        enc.update(int(v) for v in np.unique(np.concatenate(res)))
    else:
        sq = np.full((2, p), -1, dtype=np.int64)
        for s in range(p):
            v = s * s % p
            if sq[0, v] < 0:
                sq[0, v] = s
            elif sq[0, v] != s:
                sq[1, v] = s
        cb = np.full((3, p), -1, dtype=np.int64)
        fill = np.zeros(p, dtype=np.int64)
        for c in range(p):
            v = int(cube[c])
            cb[fill[v], v] = c
            fill[v] += 1
        chunk = max(1, 2_000_000 // p)
        res = []
        for lo in range(0, p, chunk):
            av = ar[lo:lo + chunk]
            Aa = cube[av][:, None]
            Bb = cube[None, :]
            val = (dd + 4 * Aa * Bb) % p
            for si in range(2):
                s = sq[si][val]
                C = (Aa + Bb + s) % p
                for cidx in range(3):
                    c = cb[cidx][C]
                    ok = (s >= 0) & (c >= 0)
                    ai, bi = np.nonzero(ok)
                    if not len(ai):
                        continue
                    a = av[ai]
                    b = bi
                    cc = c[ai, bi]
                    Av, Bv, Cv = cube[a], cube[b], cube[cc]
                    la = labtab[4 * b * cc % p, 4 * (Av - Bv - Cv) % p]
                    lb = labtab[4 * a * cc % p, 4 * (Bv - Av - Cv) % p]
                    lc = labtab[4 * a * b % p, 4 * (Cv - Av - Bv) % p]
                    good = (la >= 0) & (lb >= 0) & (lc >= 0)
                    tri = np.sort(np.stack([la[good], lb[good], lc[good]], axis=1), axis=1)
                    res.append(np.unique((tri[:, 0] * count + tri[:, 1]) * count + tri[:, 2]))
        if res:
            enc.update(int(v) for v in np.unique(np.concatenate(res)))
    return lab, enc, count


def classes(d, m, off):
    buckets = [[], [], []]
    for i, j in product(range(m), repeat=2):
        if d == 68:
            if (i + j - off) % 3:
                continue
            buckets[i % 3].append(i * m + j)
        else:
            buckets[(i - j) % 3].append(i * m + j)
    return buckets


def lift(cands, old, m):
    out = []
    f = m // old
    offs = np.array([(x * old) * m + y * old for x in range(f) for y in range(f)], dtype=np.int64)
    i, j = np.divmod(cands, old)
    base = i * m + j
    n = len(offs)
    # all combinations of three independent lifts
    c0 = (base[:, 0][:, None] + offs[None, :])
    c1 = (base[:, 1][:, None] + offs[None, :])
    c2 = (base[:, 2][:, None] + offs[None, :])
    R0 = np.repeat(c0, n * n, axis=1).ravel()
    R1 = np.tile(np.repeat(c1, n, axis=1), (1, n)).ravel()
    R2 = np.tile(c2, (1, n * n)).ravel()
    return np.stack([R0, R1, R2], axis=1)


def is_prime(n):
    if n < 2:
        return False
    q = 2
    while q * q <= n:
        if n % q == 0:
            return False
        q += 1
    return True


def run(d, off, bounds, extra=(), inert_rule=True, brute_upto=0, basis=None, field=None, log=print,
        stages=(12, 36, 72), want=None):
    basis = basis or BASIS[d]
    field = field or FIELD[d]
    cands = None
    old = 0
    for m, bound in zip(stages, bounds):
        if cands is None:
            cl = classes(d, m, off)
            cands = np.array(list(product(*cl)), dtype=np.int64)
        else:
            cands = lift(cands, old, m)
        log(f'd={d} off={off} m={m} start {len(cands)}')
        primes = [p for p in range(5, bound + 1) if is_prime(p) and (6 * d) % p]
        primes += [p for p in extra if p not in primes and (6 * d) % p and is_prime(p)]
        trace = []
        for p in primes:
            if any(den % p == 0 for q in basis for den in (q[1], q[3])):
                # basis point has a pole at p: still fine (reduces to O) but keep code simple -> handled by red()
                pass
            lab, enc, count = local_data(p, d, m, basis, field, inert_rule, brute=(p <= brute_upto))
            if enc is None:
                continue
            l = np.sort(lab[cands], axis=1)
            code = (l[:, 0] * count + l[:, 1]) * count + l[:, 2]
            keep = np.isin(code, np.fromiter(enc, dtype=np.int64, count=len(enc)))
            if not keep.all():
                cands = cands[keep]
                trace.append((p, len(cands)))
        log(f'  m={m} primes<= {bound} (+{list(extra)}): {trace}')
        log(f'  m={m} survivors {len(cands)}')
        old = m
        got = {tuple(int(v) for v in r) for r in cands}
        if want is not None:
            w = want(m)
            log(f'  m={m} equals expected set: {got == w}; expected {len(w)}; extra {len(got - w)}; missing {len(w - got)}')
        else:
            if off:
                w = {(m - 2, (m - 2) * m, m * m - 1)}
            else:
                neg = lambda r: (-(r // m) % m) * m + (-(r % m) % m)
                w = {(0, t, neg(t)) for t in classes(d, m, 0)[1]}
            log(f'  m={m} equals boundary formula: {got == w}; boundary size {len(w)}; '
                f'non-boundary survivors {len(got - w)}; missing boundary {len(w - got)}')
    return cands


if __name__ == '__main__':
    args = sys.argv[1:]
    d, off = int(args[0]), int(args[1])
    inert = '--noinert' not in args
    b = [300, 300, 300]
    extra = ()
    brute = 0
    for i, a in enumerate(args):
        if a == '--bound':
            b = [int(v) for v in args[i + 1].split(',')]
        if a == '--extra':
            extra = tuple(int(v) for v in args[i + 1].split(','))
        if a == '--brute':
            brute = int(args[i + 1])
    run(d, off, b, extra, inert, brute)
