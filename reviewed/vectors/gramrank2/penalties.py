#!/usr/bin/env python3
"""Distribution of final penalties of the local searches (how far from feasible)."""
import sys
import numpy as np
MU0 = 0.05
from solver import Model
r = int(sys.argv[1]); kinds = tuple(sys.argv[2].split(",")); trials = int(sys.argv[3]); seed = int(sys.argv[4])
ITERS = int(sys.argv[5]) if len(sys.argv) > 5 else 300
mdl = Model(kinds, r)
rng = np.random.default_rng(seed)
vals = []
best = (1e9, None)
for t in range(trials):
    V0 = rng.normal(size=(9, r))
    mode = rng.integers(0, 3)
    if mode == 1:
        base = rng.normal(size=(3, r)); V0 = np.repeat(base, 3, axis=0) + 0.2 * rng.normal(size=(9, r))
    elif mode == 2:
        V0 = rng.normal(size=(1, r)) + 0.3 * rng.normal(size=(9, r))
    V0 = V0 * np.sqrt(9 / (V0 * V0).sum())
    x0 = np.concatenate([V0.ravel(), mdl.init_masses(V0, rng)])
    x, val = mdl.solve(x0, iters=ITERS)
    vals.append(val)
    print(f'trial {t}: penalty {val:.4e}', flush=True)
    if val < best[0]:
        best = (val, x)
vals = np.sort(vals)
print(f"# r={r} kinds={kinds} trials={trials}")
print("sorted penalties (smallest 15):", np.array2string(vals[:15], precision=5))
print("median penalty:", float(np.median(vals)))
print("best near-solution:")
print(mdl.report(best[1]))
res = mdl.residual_jac(best[1], jac=False)
M = len(mdl.N)
print("  residual norms: h", np.abs(res[:9]).max().round(4), " g", np.abs(res[9:27]).max().round(4), " hard", res[27:27+M].max().round(4), " soft", res[27+M:27+2*M].max().round(4))
