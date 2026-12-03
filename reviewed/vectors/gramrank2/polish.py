#!/usr/bin/env python3
"""Local search around a structured candidate: start from the candidate with its
convex-optimal masses, perturb, and minimise the joint penalty over (V, masses)."""
import sys
import numpy as np
from solver import Model
from convex import fixed_data, fista, candidates
kinds = tuple(sys.argv[1].split(",")); name = sys.argv[2]; trials = int(sys.argv[3]); noise = float(sys.argv[4])
mdl = Model(kinds, 2)
V0 = candidates()[name]; V0 = V0 * np.sqrt(9 / (V0 * V0).sum())
rng = np.random.default_rng(3)
best = (1e9, None)
vals = []
for t in range(trials):
    V = V0 + noise * rng.normal(size=V0.shape) * (t > 0)
    V = V * np.sqrt(9 / (V * V).sum())
    A, b, D, q, keep = fixed_data(mdl, V)
    m, F0 = fista(A, b, D, q, 3000)
    x0 = np.concatenate([V.ravel(), np.sqrt(m + 1e-4)])
    x, val = mdl.solve(x0, iters=400)
    vals.append(val)
    print(f"start {t}: convex F at start {F0:.4f} -> joint penalty {val:.6f}", flush=True)
    if val < best[0]: best = (val, x)
print("best joint penalty:", best[0])
print(mdl.report(best[1]))
res = mdl.residual_jac(best[1], jac=False); M = len(mdl.N)
print("  max residuals: h %.4f g %.4f hard %.4f soft %.4f" % (abs(res[:9]).max(), abs(res[9:27]).max(), res[27:27+M].max(), res[27+M:27+2*M].max()))
