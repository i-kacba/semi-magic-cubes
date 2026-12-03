#!/usr/bin/env python3
"""Rank-2 solutions of the model with LINE-level floors only (axis-prime world):
are they all (approximately) constant along rows or along columns?"""
import sys, pickle
import numpy as np
from solver import Model
from atoms import LINES
from ablate_util import restrict

r = 2; kinds = tuple(sys.argv[1].split(",")); trials = int(sys.argv[2]); seed = int(sys.argv[3])
mdl = Model(kinds, r); restrict(mdl, {'line'})
rng = np.random.default_rng(seed)
sols = []
for t in range(trials):
    V0 = rng.normal(size=(9, r))
    mode = rng.integers(0, 3)
    if mode == 1:
        base = rng.normal(size=(3, r)); V0 = np.repeat(base, 3, axis=0) + 0.2 * rng.normal(size=(9, r))
    elif mode == 2:
        V0 = rng.normal(size=(1, r)) + 0.3 * rng.normal(size=(9, r))
    x0 = np.concatenate([V0.ravel(), np.abs(rng.normal(size=len(mdl.atoms))) * 0.3])
    x, val = mdl.solve(x0)
    if val < 1e-14:
        V, m, U, q = mdl.quantities(x)
        G = V.reshape(3, 3, r)
        tot = ((V - V.mean(0)) ** 2).sum()
        rowvar = ((G - G.mean(1, keepdims=True)) ** 2).sum()
        colvar = ((G - G.mean(0, keepdims=True)) ** 2).sum()
        sols.append(x)
        print(f"trial {t} mode {mode}: within-row var {rowvar:.4f}  within-col var {colvar:.4f}  total {tot:.4f}  all-mass {m[-1]:.3f}", flush=True)
        print("   V rows:", G.round(2).tolist(), flush=True)
pickle.dump(sols, open(f"lineonly_{seed}.pkl", "wb"))
print("# feasible:", len(sols), "of", trials)
