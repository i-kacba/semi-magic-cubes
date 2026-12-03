#!/usr/bin/env python3
"""Leading-order ("tropical") model of the nine cell vectors of a square.

Cells are indexed 0..8 = (i,j) -> 3i+j.  A line is a transversal.  For every
line pi and cell c in pi the model has
    h_c = K_pi + X1_{pi,c} + Xw_{pi,c},      2<v_a,v_b> = 2 X1_{pi,c} - Xw_{pi,c}
({a,b,c} = pi).  (h, K) comes from the atoms: single cell (s_c), transversal
(t_pi), X-shape (y_{pi,tau}), everything (z).

penalty(params, r) = sum of squared violations of
  (a) s_c >= 0, t, y, z >= 0, X1 >= 0, Xw >= 0,
  (b) line floors  |v_a + v_b + m v_c|^2 >= K + (3 if m == 0 else 1) X1_c
                   H(v_a + w v_b + alpha v_c) >= K + (3/2 if alpha == 0 else 1/2) Xw_c
      for small integers m and Eisenstein integers alpha (all three choices of c),
  (c) K-floor: |n.v|^2 >= K_pi or n.v = 0 for small integer n,
  (d) normalisation sum h = 9.
"""
import itertools
import numpy as np

W = np.exp(2j * np.pi / 3)
CELLS = [(i, j) for i in range(3) for j in range(3)]
IDX = {c: k for k, c in enumerate(CELLS)}
LINES = []      # (cells tuple, sign)
for p in itertools.permutations(range(3)):
    inv = sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j])
    LINES.append((tuple(IDX[(i, p[i])] for i in range(3)), 1 if inv % 2 == 0 else -1))
EVEN = [k for k, (_, s) in enumerate(LINES) if s == 1]
ODD = [k for k, (_, s) in enumerate(LINES) if s == -1]
XS = [(e, o) for e in EVEN for o in ODD]   # X-shape = union of an even and an odd line
LINES_OF = {c: [k for k, (cells, _) in enumerate(LINES) if c in cells] for c in range(9)}

SMALL_M = list(range(-4, 5))
ALPHAS = [a + b * W for a in range(-3, 4) for b in range(-3, 4)]
SMALL_N = [n for n in itertools.product(range(-3, 4), repeat=3) if any(n)]


def unpack(params, r):
    V = params[: 9 * r].reshape(9, r)
    rest = params[9 * r:]
    t = rest[:6]
    y = rest[6:15]
    z = rest[15]
    return V, t, y, z


def derived(params, r):
    V, t, y, z = unpack(params, r)
    h = (V * V).sum(axis=1)
    K = np.array(t, dtype=float) + z
    cover = np.zeros(9) + z
    for k in range(6):
        for c in LINES[k][0]:
            cover[c] += t[k]
    for q, (e, o) in enumerate(XS):
        K[e] += y[q]
        K[o] += y[q]
        for c in set(LINES[e][0]) | set(LINES[o][0]):
            cover[c] += y[q]
    s = h - cover
    X1 = np.zeros((6, 3))
    Xw = np.zeros((6, 3))
    for k, (cells, _) in enumerate(LINES):
        for pos in range(3):
            c = cells[pos]
            a, b = [cells[q] for q in range(3) if q != pos]
            X = h[c] - K[k]
            g = 2 * V[a] @ V[b]
            X1[k, pos] = (X + g) / 3
            Xw[k, pos] = (2 * X - g) / 3
    return V, h, K, s, X1, Xw, t, y, z


def violations(params, r, floors=True, kfloor=True):
    V, h, K, s, X1, Xw, t, y, z = derived(params, r)
    out = []
    neg = lambda x: np.minimum(x, 0.0)
    out.append(neg(s)); out.append(neg(t)); out.append(neg(y)); out.append(np.array([min(z, 0.0)]))
    out.append(neg(X1).ravel()); out.append(neg(Xw).ravel())
    out.append(np.array([h.sum() - 9.0]))
    if floors:
        fl = []
        for k, (cells, _) in enumerate(LINES):
            for pos in range(3):
                c = cells[pos]
                a, b = [cells[q] for q in range(3) if q != pos]
                S = V[a] + V[b]
                x1 = max(X1[k, pos], 0.0)
                xw = max(Xw[k, pos], 0.0)
                for m in SMALL_M:
                    u = S + m * V[c]
                    q = u @ u
                    viol = max(0.0, K[k] + (3 if m == 0 else 1) * x1 - q)
                    fl.append(-min(viol, q + x1))      # escape: exact relation and no type-1 excess
                for sgn in (W, np.conj(W)):
                    Sw = V[a] + sgn * V[b]
                    for al in ALPHAS:
                        u = Sw + al * V[c]
                        q = (abs(u) ** 2).sum()
                        viol = max(0.0, K[k] + (1.5 if al == 0 else 0.5) * xw - q)
                        fl.append(-min(viol, q + xw))
        out.append(np.array(fl))
    if kfloor:
        kf = []
        for k, (cells, _) in enumerate(LINES):
            A = V[list(cells)]
            for n in SMALL_N:
                u = np.array(n) @ A
                q = u @ u
                viol = max(0.0, K[k] - q)
                kf.append(-min(viol, q))     # escape: n.v = 0 exactly
        out.append(np.array(kf))
    return np.concatenate(out)


def penalty(params, r, **kw):
    v = violations(params, r, **kw)
    return float(v @ v)
