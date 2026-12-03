#!/usr/bin/env python3
"""For a FIXED configuration V the mass problem is convex:
     minimise  F(m) = |A m - b|^2 + |(D m - q)_+|^2   over m >= 0,
A, b = the 27 Gram equations, D, q = the depth floors (floors that may be escaped by an
exact relation, i.e. q = 0 and not 'never zero', use only the hard part of D).
Solved by accelerated projected gradient (FISTA with restart).  F_min > 0 means that no
choice of masses makes V a leading-order shape."""
import sys
import numpy as np
from solver import Model

def fixed_data(mdl, V, tol=1e-9):
    h = (V * V).sum(1); g = 2 * (V[mdl.pa] * V[mdl.pb]).sum(1)
    A = np.vstack([mdl.Ah, mdl.Ag]); b = np.concatenate([h, g])
    U = mdl.Nc @ V; q = (abs(U) ** 2).sum(1)
    esc = (q < tol) & ~mdl.noesc
    D = np.where(esc[:, None], mdl.Dhard, mdl.D)
    keep = D.any(1)
    return A, b, D[keep], q[keep], keep

def fista(A, b, D, q, iters=6000, seed=0):
    n = A.shape[1]
    # Lipschitz bound by power iteration on A^T A + D^T D
    x = np.random.default_rng(seed).normal(size=n)
    for _ in range(30):
        x = A.T @ (A @ x) + D.T @ (D @ x); L = np.linalg.norm(x); x /= L
    L *= 2.0
    m = np.zeros(n); y = m.copy(); t = 1.0
    def F(m):
        r1 = A @ m - b; r2 = np.maximum(D @ m - q, 0); return r1 @ r1 + r2 @ r2
    Fold = F(m)
    for it in range(iters):
        r1 = A @ y - b; r2 = np.maximum(D @ y - q, 0)
        grad = 2 * (A.T @ r1 + D.T @ r2)
        mn = np.maximum(y - grad / L, 0)
        tn = (1 + np.sqrt(1 + 4 * t * t)) / 2
        y = mn + (t - 1) / tn * (mn - m)
        Fn = F(mn)
        if Fn > Fold:            # restart momentum
            y = mn.copy(); tn = 1.0
        m, t, Fold = mn, tn, Fn
    return m, Fold

def candidates():
    ang = lambda t: np.array([np.cos(t), np.sin(t)])
    e = np.array([1.0, 0.0]); f = np.array([0.0, 1.0])
    T = {}
    T["all-equal"] = np.repeat(ang(0.3)[None, :], 9, 0)
    T["row-Mercedes"] = np.repeat(np.array([ang(0), ang(2*np.pi/3), ang(4*np.pi/3)]), 3, 0)
    T["T-row (e, e+f, e-f)"] = np.repeat(np.array([e, e + f, e - f]), 3, 0)
    g = np.zeros((3, 3, 2))
    g[0, 0] = e; g[1, 1] = e + f; g[2, 2] = e - f; g[1, 2] = e - f; g[2, 1] = e + f
    g[0, 1] = 2 * e; g[0, 2] = 2 * f; g[1, 0] = 2 * f; g[2, 0] = 2 * e
    T["T-corner"] = g.reshape(9, 2)
    rng = np.random.default_rng(5)
    for k in range(3):
        T[f"row-constant random {k}"] = np.repeat(rng.normal(size=(3, 2)), 3, 0)
    for k in range(3):
        T[f"generic random {k}"] = rng.normal(size=(9, 2))
    return T

if __name__ == "__main__":
    kinds = tuple(sys.argv[1].split(","))
    iters = int(sys.argv[2]) if len(sys.argv) > 2 else 6000
    mdl = Model(kinds, 2)
    print(f"# atoms={len(mdl.atoms)} kinds={kinds}  (sum of the nine heights normalised to 9)", flush=True)
    for name, V in candidates().items():
        V = V * np.sqrt(9 / (V * V).sum())
        A, b, D, q, keep = fixed_data(mdl, V)
        m, Fmin = fista(A, b, D, q, iters)
        r1 = A @ m - b; r2 = np.maximum(D @ m - q, 0)
        big = [(mdl.atoms[j].name, round(float(m[j]), 3)) for j in np.argsort(-m)[:8] if m[j] > 1e-3]
        print(f"{name:24s} F_min = {Fmin:.4e}   max |Gram residual| = {abs(r1).max():.3f}   max floor excess = {r2.max():.3f}", flush=True)
        print("      largest masses:", big, flush=True)
