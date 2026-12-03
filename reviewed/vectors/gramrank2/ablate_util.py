import numpy as np
from atoms import LINES, CELLS, IDX
def restrict(mdl, fams):
    nz = (mdl.N != 0).any(-1)
    line_sets = [set(c) for c, _ in LINES]
    keep = []
    for row in nz:
        s = set(np.where(row)[0]); f = set()
        if any(s <= L for L in line_sets): f.add('line')
        for c in range(9):
            i0, j0 = CELLS[c]
            blk = {IDX[(i, j)] for i in range(3) for j in range(3) if i != i0 and j != j0} | {c}
            if s <= blk: f.add('block')
        if len(s) <= 2: f.add('pair')
        keep.append(bool(f & fams))
    keep = np.array(keep)
    mdl.N, mdl.Nc, mdl.D, mdl.Dhard = mdl.N[keep], mdl.Nc[keep], mdl.D[keep], mdl.Dhard[keep]
