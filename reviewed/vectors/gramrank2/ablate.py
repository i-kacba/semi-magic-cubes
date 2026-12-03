#!/usr/bin/env python3
"""Which floor families are needed for the rank-2 infeasibility (axis-prime world)?
family 'line'  : test vectors supported on one transversal
family 'block' : test vectors supported on a cell and its complementary 2x2 block
family 'pair'  : support <= 2
family 'all'   : everything
"""
import sys
import numpy as np
from solver import Model
from atoms import LINES, CELLS, IDX

def supports(mdl):
    nz = (mdl.N != 0).any(-1)
    line_sets = [set(c) for c, _ in LINES]
    fam = []
    for row in nz:
        s = set(np.where(row)[0])
        f = set()
        if any(s <= L for L in line_sets): f.add('line')
        for c in range(9):
            i0, j0 = CELLS[c]
            blk = {IDX[(i, j)] for i in range(3) for j in range(3) if i != i0 and j != j0} | {c}
            if s <= blk: f.add('block')
        if len(s) <= 2: f.add('pair')
        fam.append(f)
    return fam

r = int(sys.argv[1]); kinds = tuple(sys.argv[2].split(",")); fams = set(sys.argv[3].split(",")); trials = int(sys.argv[4]); seed = int(sys.argv[5])
mdl = Model(kinds, r)
if 'all' not in fams:
    fam = supports(mdl)
    keep = np.array([bool(f & fams) for f in fam])
    mdl.N, mdl.Nc, mdl.D, mdl.Dhard = mdl.N[keep], mdl.Nc[keep], mdl.D[keep], mdl.Dhard[keep]
rng = np.random.default_rng(seed)
vals = []; best = (1e9, None)
for t in range(trials):
    V0 = rng.normal(size=(9, r))
    mode = rng.integers(0, 3)
    if mode == 1:
        base = rng.normal(size=(3, r)); V0 = np.repeat(base, 3, axis=0) + 0.2 * rng.normal(size=(9, r))
    elif mode == 2:
        V0 = rng.normal(size=(1, r)) + 0.3 * rng.normal(size=(9, r))
    x0 = np.concatenate([V0.ravel(), np.abs(rng.normal(size=len(mdl.atoms))) * 0.3])
    x, val = mdl.solve(x0)
    vals.append(val)
    if val < best[0]: best = (val, x)
vals = np.sort(vals)
print(f"# r={r} kinds={kinds} families={sorted(fams)} floors={len(mdl.N)} trials={trials}")
print("smallest penalties:", np.array2string(vals[:8], precision=6), " #<1e-12:", int((vals < 1e-12).sum()))
if best[0] < 1e-10:
    print(mdl.report(best[1]))
