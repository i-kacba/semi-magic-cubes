#!/usr/bin/env python3
"""Random-restart search for nonzero solutions of the leading-order model in rank r."""
import sys
import numpy as np
from model import violations, penalty, derived, LINES, XS

def num_jac(f, x, eps=1e-6):
    f0 = f(x)
    J = np.zeros((len(f0), len(x)))
    for i in range(len(x)):
        d = np.zeros_like(x); d[i] = eps
        J[:, i] = (f(x + d) - f(x - d)) / (2 * eps)
    return f0, J

def lm(f, x, iters=200):
    lam = 1e-2
    f0 = f(x); best = f0 @ f0
    for _ in range(iters):
        f0, J = num_jac(f, x)
        g = J.T @ f0
        A = J.T @ J
        improved = False
        for _ in range(8):
            try:
                step = np.linalg.solve(A + lam * np.eye(len(x)), -g)
            except np.linalg.LinAlgError:
                lam *= 10; continue
            f1 = f(x + step); val = f1 @ f1
            if val < best:
                x = x + step; best = val; lam = max(lam / 3, 1e-9); improved = True; break
            lam *= 10
        if not improved or best < 1e-22:
            break
    return x, best

def describe(x, r):
    V, h, K, s, X1, Xw, t, y, z = derived(x, r)
    np.set_printoptions(precision=3, suppress=True, linewidth=200)
    print("  h (3x3):", h.reshape(3, 3).tolist())
    print("  V:", V.round(3).tolist())
    print("  K:", K.round(3), " t:", t.round(3), " y:", y.round(3), " z:", round(float(z), 3))
    print("  s:", s.round(3))
    print("  X1:", X1.round(3).tolist())
    print("  Xw:", Xw.round(3).tolist())

def main():
    r = int(sys.argv[1]); trials = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = np.random.default_rng(seed)
    f = lambda x: violations(x, r)
    found = []
    for trial in range(trials):
        x0 = np.concatenate([rng.normal(size=9 * r), np.abs(rng.normal(size=16)) * rng.choice([0, 0.3, 1.0])])
        x, val = lm(f, x0)
        if val < 1e-14:
            V, h, K, s, X1, Xw, t, y, z = derived(x, r)
            key = tuple(np.sort(h).round(2)) + tuple(np.sort(K).round(2))
            if key not in [k for k, _ in found]:
                found.append((key, x))
                print(f"trial {trial}: feasible, penalty {val:.2e}")
                describe(x, r)
    print("distinct feasible shapes found:", len(found), "of", trials, "trials")

if __name__ == "__main__":
    main()
