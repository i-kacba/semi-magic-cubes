"""Exhaustive finite-field check of the coset classification for the gap variety W.

F: x^3 - y^3 = 1 (model Y^2 = X^3 - 432, x = (Y+36)/(6X), y = (Y-36)/(6X)).
A row is an affine map t -> (a + alpha t, b + beta t) from F to F^2 and carries
        Phi_r(t) = y(b + beta t) / x(a + alpha t),      m_1(t) = x(a + alpha t)^3,
so that its three cell values are (m_1 - 1, m_1, m_1 + Phi^-3) in the normalization
Q_0 - Q_1 = 1.  An elliptic coset in W is a triple of rows with the same function Phi.

This script enumerates ALL rows with slopes in {0, units}^2 \\ {(0,0)} and all base
points over F_p, groups them by the function Phi (exact: divisor plus one value), and
verifies REPORT.md, Proposition 3.3:
  (U1) a constant Phi with a moving row has Phi^3 = -1;
  (U2) for non-constant Phi the number of distinct rows (distinct m_1) with that Phi
       is at most 4, and it is at least 3 only when Phi is a single dipole;
  (U3) in every triple of distinct rows with a common non-constant Phi two of the nine
       cell functions are equal or opposite.
Run:  python3 -B ueno_gap.py [p]      (p = 1 mod 3; default 73)
"""
import sys
from collections import Counter, defaultdict
from itertools import combinations
import numpy as np


def build(p):
    w = next(z for z in range(2, p) if pow(z, 3, p) == 1)
    sq = {}
    for yv in range(p):
        sq.setdefault(yv * yv % p, []).append(yv)
    pts = [None]
    for X in range(p):
        for Y in sq.get((X ** 3 - 432) % p, []):
            pts.append((X, Y))
    idx = {P: i for i, P in enumerate(pts)}
    N = len(pts)

    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        (x1, y1), (x2, y2) = P, Q
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if P == Q:
            lam = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)

    ADD = np.zeros((N, N), dtype=np.int32)
    for i, P in enumerate(pts):
        for j, Q in enumerate(pts):
            ADD[i, j] = idx[add(P, Q)]
    neg = lambda P: None if P is None else (P[0], (-P[1]) % p)
    om = lambda P: None if P is None else (P[0] * w % p, P[1])
    units = {'1': lambda P: P, '-1': neg, 'w': om, '-w': lambda P: neg(om(P)),
             'w2': lambda P: om(om(P)), '-w2': lambda P: neg(om(om(P)))}
    MUL = {'0': np.zeros(N, dtype=np.int32)}
    for name, f in units.items():
        MUL[name] = np.array([idx[f(P)] for P in pts], dtype=np.int32)
    INF = p
    xv = np.full(N, INF, dtype=np.int32)
    yv = np.full(N, INF, dtype=np.int32)
    for i, P in enumerate(pts):
        if P is None or P[0] == 0:
            continue
        inv = pow(6 * P[0], -1, p)
        xv[i] = (P[1] + 36) * inv % p
        yv[i] = (P[1] - 36) * inv % p
    # sanity: x^3 - y^3 = 1 at finite points, three zeros and three poles each
    for i in range(N):
        if xv[i] != INF:
            assert (pow(int(xv[i]), 3, p) - pow(int(yv[i]), 3, p) - 1) % p == 0
    assert (xv == 0).sum() == 3 and (yv == 0).sum() == 3 and (xv == INF).sum() == 3
    return N, ADD, MUL, xv, yv, INF


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 73
    assert p % 3 == 1
    N, ADD, MUL, xv, yv, INF = build(p)
    Q = p + 1                                   # code for an indeterminate quotient
    # quotient table num/den on P^1 codes
    T = np.zeros((p + 1, p + 1), dtype=np.int32)
    inv = [0] + [pow(z, -1, p) for z in range(1, p)]
    for num in range(p + 1):
        for den in range(p + 1):
            if num == INF:
                T[num, den] = Q if den == INF else INF
            elif den == INF:
                T[num, den] = 0
            elif den == 0:
                T[num, den] = Q if num == 0 else INF
            else:
                T[num, den] = num * inv[den] % p
    cube = np.array([pow(z, 3, p) for z in range(p)] + [INF], dtype=np.int32)
    names = list(MUL)
    bydiv = defaultdict(set)                    # divisor -> set of (Phi vector, m_1 vector)
    const_phi = Counter()
    rows = 0
    for al in names:
        XA = xv[ADD[:, MUL[al]]]                # XA[a, t] = x(a + al t)
        ZX, PX = (XA == 0).astype(np.int8), (XA == INF).astype(np.int8)
        M1 = cube[XA]
        for be in names:
            if al == '0' and be == '0':
                continue
            YB = yv[ADD[:, MUL[be]]]            # YB[b, t]
            ZY, PY = (YB == 0).astype(np.int8), (YB == INF).astype(np.int8)
            for a in range(N):
                if al == '0' and xv[a] in (0, INF):
                    continue
                phi = T[YB, XA[a][None, :]].astype(np.int16)     # phi[b, t]
                div = ZY - PY - ZX[a][None, :] + PX[a][None, :]
                m1 = M1[a].astype(np.int16).tobytes()
                for b in range(N):
                    if be == '0' and yv[b] in (0, INF):
                        continue
                    rows += 1
                    d = div[b]
                    if not d.any():                         # Phi constant
                        vals = set(int(v) for v in phi[b] if v != Q)
                        assert len(vals) == 1
                        const_phi[vals.pop()] += 1
                        continue
                    bydiv[d.tobytes()].add((phi[b].tobytes(), m1))
    # split each divisor class by the multiplicative constant (functions with equal
    # divisors are proportional; compare at a point where both are determinate)
    groups = defaultdict(set)
    phis = {}
    for dkey, items in bydiv.items():
        items = sorted(items)
        base = np.frombuffer(items[0][0], dtype=np.int16).astype(np.int64)
        okb = (base != Q) & (base != 0) & (base != INF)
        for ph, m1 in items:
            v = np.frombuffer(ph, dtype=np.int16).astype(np.int64)
            ok = okb & (v != Q) & (v != 0) & (v != INF)
            assert ok.sum() >= 20
            ratios = set((int(x) * pow(int(y), -1, p)) % p for x, y in zip(v[ok], base[ok]))
            assert len(ratios) == 1, 'equal divisors must give proportional functions'
            key = dkey + ratios.pop().to_bytes(2, 'little')
            groups[key].add(m1)
            if key not in phis or (v == Q).sum() < (phis[key] == Q).sum():
                phis[key] = v.astype(np.int32)
    print(f'p = {p}: #F(F_p) = {N}, rows enumerated = {rows}, distinct non-constant Phi = {len(groups)}')
    # (U1)
    bad_const = {v for v in const_phi if (pow(v, 3, p) + 1) % p}
    print(f'(U1) constant Phi with a moving row: values {sorted(const_phi)}; '
          f'all satisfy Phi^3 = -1: {not bad_const}')
    assert not bad_const
    # (U2), (U3)
    sizes = Counter()
    dip = Counter()
    triples = Counter()
    for key, ms in groups.items():
        d = np.frombuffer(key[:N], dtype=np.int8)
        single = (np.abs(d).max() == 1) and (d != 0).sum() == 6
        sizes[len(ms)] += 1
        if len(ms) >= 3:
            dip[single] += 1
            assert single and len(ms) <= 4
            phi = phis[key]
            ok = (phi != Q) & (phi != 0) & (phi != INF)
            g = np.array([pow(pow(int(v), 3, p), -1, p) if o else 0 for v, o in zip(phi, ok)])
            vecs = [np.frombuffer(m, dtype=np.int16).astype(np.int64) for m in ms]
            for tri in combinations(vecs, 3):
                good = ok.copy()
                for m in tri:
                    good &= (m != INF)
                assert good.sum() >= 30
                cells = []
                for m in tri:
                    cells += [(m - 1) % p, m % p, (m + g) % p]
                eq = opp = False
                for u, v in combinations(range(9), 2):
                    if ((cells[u] - cells[v])[good] % p == 0).all():
                        eq = True
                    if ((cells[u] + cells[v])[good] % p == 0).all():
                        opp = True
                triples['equal pair' if eq else ('opposite pair' if opp else 'NONE')] += 1
    print(f'(U2) number of Phi by count of distinct rows: {dict(sorted(sizes.items()))}; '
          f'Phi with >= 3 rows that are single dipoles: {dip[True]}, others: {dip[False]}')
    print(f'(U3) triples of distinct rows with a common Phi: {dict(triples)}')
    assert triples['NONE'] == 0 and max(sizes) <= 4
    print('all checks passed')


if __name__ == '__main__':
    main()
