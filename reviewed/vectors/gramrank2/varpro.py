#!/usr/bin/env python3
"""Variable projection: minimise  F(V) = min_{m>=0} [ |A m - b(V)|^2 + |(D m - q(V))_+|^2 ]
over the nine vectors V by gradient descent (Danskin), starting at a structured candidate
(optionally perturbed).  Tells whether a genuine leading-order shape lies near the candidate."""
import sys
import numpy as np
from solver import Model
from convex import candidates

def setup(mdl, V, tol=1e-9):
    h = (V * V).sum(1); g = 2 * (V[mdl.pa] * V[mdl.pb]).sum(1)
    U = mdl.Nc @ V; q = (abs(U) ** 2).sum(1)
    esc = (q < tol) & ~mdl.noesc
    D = np.where(esc[:, None], mdl.Dhard, mdl.D)
    return np.concatenate([h, g]), U, q, D

def inner(A, b, D, q, m, L, iters):
    y = m.copy(); t = 1.0
    def F(m):
        r1 = A @ m - b; r2 = np.maximum(D @ m - q, 0); return r1 @ r1 + r2 @ r2
    Fold = F(m)
    for _ in range(iters):
        r1 = A @ y - b; r2 = np.maximum(D @ y - q, 0)
        mn = np.maximum(y - 2 * (A.T @ r1 + D.T @ r2) / L, 0)
        tn = (1 + np.sqrt(1 + 4 * t * t)) / 2
        y = mn + (t - 1) / tn * (mn - m)
        Fn = F(mn)
        if Fn > Fold: y = mn.copy(); tn = 1.0
        m, t, Fold = mn, tn, Fn
    return m, Fold

def main():
    kinds = tuple(sys.argv[1].split(",")); name = sys.argv[2]; steps = int(sys.argv[3]); noise = float(sys.argv[4]); seed = int(sys.argv[5])
    mdl = Model(kinds, 2)
    A = np.vstack([mdl.Ah, mdl.Ag])
    x = np.random.default_rng(0).normal(size=A.shape[1])
    for _ in range(30):
        x = A.T @ (A @ x) + mdl.D.T @ (mdl.D @ x); L = np.linalg.norm(x); x /= L
    L *= 2.0
    rng = np.random.default_rng(seed)
    V = candidates()[name]; V = V + noise * rng.normal(size=V.shape); V = V * np.sqrt(9 / (V * V).sum())
    m = np.zeros(A.shape[1]); step = 0.05
    b, U, q, D = setup(mdl, V); m, F = inner(A, b, D, q, m, L, 3000)
    print(f"# {kinds} start {name} noise {noise}: F = {F:.5f}", flush=True)
    for it in range(steps):
        r1 = A @ m - b; r2 = np.maximum(D @ m - q, 0)
        # dF/dV: b = (h, g) and q depend on V
        G = np.zeros_like(V)
        G += -2 * r1[:9, None] * 2 * V
        for i in range(len(mdl.pa)):
            a, c = mdl.pa[i], mdl.pb[i]
            G[a] += -2 * r1[9 + i] * 2 * V[c]; G[c] += -2 * r1[9 + i] * 2 * V[a]
        act = r2 > 0
        dq = 2 * np.real(np.conj(mdl.Nc[act])[:, :, None] * U[act][:, None, :])     # (n,9,2)
        G += -2 * np.tensordot(r2[act], dq, axes=1)
        G -= (G * V).sum() / (V * V).sum() * V          # stay on the sphere sum h = 9
        while step > 1e-7:
            Vn = V - step * G / (np.linalg.norm(G) + 1e-12); Vn = Vn * np.sqrt(9 / (Vn * Vn).sum())
            bn, Un, qn, Dn = setup(mdl, Vn); mn, Fn = inner(A, bn, Dn, qn, m, L, 800)
            if Fn < F: break
            step /= 2
        if step <= 1e-7: break
        V, b, U, q, D, m, F = Vn, bn, Un, qn, Dn, mn, Fn; step *= 1.5
        if it % 5 == 0: print(f"  step {it}: F = {F:.6f}", flush=True)
    print(f"final F = {F:.6f}")
    print("V =", V.round(3).tolist())
    big = [(mdl.atoms[j].name, round(float(m[j]), 3)) for j in np.argsort(-m)[:16] if m[j] > 1e-3]
    print("masses:", big)

if __name__ == "__main__":
    main()
