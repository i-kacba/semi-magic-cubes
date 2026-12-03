#!/usr/bin/env python3
"""For a FIXED configuration V (nine vectors) minimise the model penalty over the atom
masses only (a convex problem in the masses).  Used to test structured shapes."""
import sys
import numpy as np
MU0 = 0.05
from solver import Model

def solve_masses(mdl, V, restarts=3, iters=400, seed=0):
    rng = np.random.default_rng(seed)
    nv = mdl.nv
    best = (1e18, None)
    for _ in range(restarts):
        x = np.concatenate([V.ravel(), mdl.init_masses(V, rng)])
        lam = 1e-2
        res, J = mdl.residual_jac(x)
        val = res @ res
        for _ in range(iters):
            Jm = J[:, nv:]
            g = Jm.T @ res; A = Jm.T @ Jm
            ok = False
            for _ in range(10):
                step = np.linalg.solve(A + lam * (np.diag(np.diag(A)) + 1e-9 * np.eye(A.shape[0])), -g)
                x2 = x.copy(); x2[nv:] += step
                r2 = mdl.residual_jac(x2, jac=False); v2 = r2 @ r2
                if v2 < val:
                    x, val, lam, ok = x2, v2, max(lam / 3, 1e-10), True; break
                lam *= 10
            if not ok or val < 1e-24: break
            res, J = mdl.residual_jac(x)
        if val < best[0]: best = (val, x)
    return best

if __name__ == "__main__":
    kinds = tuple(sys.argv[1].split(","))
    mdl = Model(kinds, 2)
    rng = np.random.default_rng(1)
    def norm(V): return V * np.sqrt(9 / (V * V).sum())
    tests = {}
    ang = lambda t: np.array([np.cos(t), np.sin(t)])
    tests["all-equal"] = np.repeat(ang(0.3)[None, :], 9, 0)
    tests["row-Mercedes"] = np.repeat(np.array([ang(0), ang(2*np.pi/3), ang(4*np.pi/3)]), 3, 0)
    for k in range(6):
        w = rng.normal(size=(3, 2)); tests[f"row-constant-random{k}"] = np.repeat(w, 3, 0)
    for k in range(4):
        w = rng.normal(size=(3, 2)); u = rng.normal(size=(3, 2))
        tests[f"additive-random{k}"] = (w[:, None, :] + u[None, :, :]).reshape(9, 2)
    e = np.array([1.0, 0.0]); f = np.array([0.0, 1.0])
    tests["T-row (e,e+f,e-f)"] = np.repeat(np.array([e, e + f, e - f]), 3, 0)
    g = np.zeros((3, 3, 2))
    # height pattern [[1,4,4],[4,2,2],[4,2,2]]: lines through (0,0) have middle (0,0)
    g[0, 0] = e; g[1, 1] = e + f; g[2, 2] = e - f; g[1, 2] = e - f; g[2, 1] = e + f
    g[0, 1] = 2 * e; g[0, 2] = 2 * f; g[1, 0] = 2 * f; g[2, 0] = 2 * e
    tests["T-corner pattern"] = g.reshape(9, 2)
    for name, V in tests.items():
        V = norm(V)
        val, x = solve_masses(mdl, V)
        print(f"{name:24s} min penalty over masses = {val:.4e}")
        if val < 1e-10:
            print(mdl.report(x))
