"""Randomized two-row check with non-unit slopes (complements ueno_gap.py).

Slopes range over {0} and units * {1, theta, 2} (theta = w - w^2, norms 1, 3, 4).
For a random row r the script scans ALL rows r' (all base points, all slopes) and lists
those with the same function Phi.  REPORT.md, Lemma 3.2 predicts that every such r' is
  repeated : m_1' = m_1                     (same row up to cube-root phases),
  swap     : y(b' + beta' t) x(a + alpha t) and x(a' + alpha' t) y(b + beta t) are constant,
  chain    : one of r, r' has a single moving point and the other has two whose
             zero/pole cosets cancel.
Functions of degree <= 24 that agree at more than 48 points coincide, so comparing
values at all determinate rational points is exact for p = 109 (108 points).
Run:  python3 -B ueno_gap2.py [p] [samples] [seed]
"""
import random
import sys
from collections import Counter
import numpy as np
import ueno_gap as U


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 109
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    N, ADD, MUL, xv, yv, INF = U.build(p)
    Q = p + 1
    T = np.zeros((p + 1, p + 1), dtype=np.int16)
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
    cube = np.array([pow(z, 3, p) for z in range(p)] + [INF], dtype=np.int16)
    units = ['1', '-1', 'w', '-w', 'w2', '-w2']
    theta = ADD[MUL['w'], MUL['-w2']]                 # theta t = w t - w^2 t
    two = ADD[np.arange(N), np.arange(N)]
    S = {'0': MUL['0']}
    for u in units:
        S[u] = MUL[u]
        S[u + '*theta'] = MUL[u][theta]
        S[u + '*2'] = MUL[u][two]
    names = list(S)
    # all x(a + al t), y(b + be t) tables
    XA = {al: xv[ADD[:, S[al]]] for al in names}
    YB = {be: yv[ADD[:, S[be]]] for be in names}
    stats = Counter()
    for it in range(samples):
        while True:
            al, be = random.choice(names), random.choice(names)
            a, b = random.randrange(N), random.randrange(N)
            if al == '0' and be == '0':
                continue
            if al == '0' and xv[a] in (0, INF):
                continue
            if be == '0' and yv[b] in (0, INF):
                continue
            phi = T[YB[be][b], XA[al][a]]
            det = phi != Q
            vals = set(int(v) for v in phi[det])
            if len(vals) > 1:
                break
        m1 = cube[XA[al][a]]
        for al2 in names:
            X2 = XA[al2]
            for be2 in names:
                if al2 == '0' and be2 == '0':
                    continue
                Y2 = YB[be2]
                phi2 = T[Y2[None, :, :], X2[:, None, :]]          # [a', b', t]
                bad = ((phi2 != phi[None, None, :]) & (phi2 != Q) & det[None, None, :]).any(axis=2)
                enough = ((phi2 != Q) & det[None, None, :]).sum(axis=2) >= 60
                for a2, b2 in zip(*np.nonzero(~bad & enough)):
                    if al2 == '0' and xv[a2] in (0, INF):
                        continue
                    if be2 == '0' and yv[b2] in (0, INF):
                        continue
                    m12 = cube[X2[a2]]
                    if (m12 == m1).all():
                        stats['repeated'] += 1
                        continue
                    # swap  <=>  y(b') x(a) and x(a') y(b) are constant functions
                    def const_product(u, v):
                        okk = (u != 0) & (u != INF) & (v != 0) & (v != INF)
                        if okk.sum() < 60:
                            return False
                        pr = (u[okk].astype(np.int64) * v[okk].astype(np.int64)) % p
                        return (pr == pr[0]).all()
                    swap = (const_product(Y2[b2], XA[al][a]) and const_product(X2[a2], YB[be][b]))
                    single1 = (al == '0') or (be == '0')
                    single2 = (al2 == '0') or (be2 == '0')
                    if swap:
                        stats['swap'] += 1
                    elif single1 != single2:
                        stats['chain'] += 1
                    else:
                        stats['OTHER'] += 1
                        print('  unexplained coincidence:', (al, be, a, b), (al2, be2, a2, b2))
        stats['samples'] += 1
    print(f'p = {p}, #F(F_p) = {N}, slopes per coordinate: {len(names)}, random rows: {stats["samples"]}')
    print('rows r\' with Phi_r\' = Phi_r by type:', {k: v for k, v in stats.items() if k != 'samples'})
    assert stats['OTHER'] == 0
    print('all coincidences explained')


if __name__ == '__main__':
    main()
