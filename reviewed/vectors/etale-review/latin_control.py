"""Positive control: on the repeated-axis (Latin) plane the six-line image contains
abelian-surface translates (report section 3, last paragraph), so the jet test must FAIL
there and the residual forms must vanish on the plane's tangent directions.
Run with both the independent code and the author's third_jets.logs."""
import sys, os
from random import Random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep_jets import setup, analyse, evalp, p, matrix4

ETALE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'etale')
sys.path.insert(0, ETALE)
import third_jets as tj  # author's code, read-only use
from jets import reduce_rows, monomials, inv
from itertools import product, combinations
from math import prod


def author_ranks(x, roots, points):
    """Author's build() pipeline, but at a given point (copied logic, no file change)."""
    e = [[int(i == j) for j in range(4)] for i in range(4)]
    A = list(zip(*[tj.logs(roots, points, [v]) for v in e]))
    pivot = next(inds for inds in combinations(range(12), 4) if reduce_rows([A[i] for i in inds], 4)[0] == 4)
    zero = [0] * 4
    def correction(residues):
        return [r[-1] for r in reduce_rows([list(A[i]) + [-residues[i]] for i in pivot], 4)[1]]
    def jets(v):
        q = tj.logs(roots, points, [v, zero])
        a = correction(q)
        rq = [(t + sum(y * z for y, z in zip(row, a))) % p for t, row in zip(q, A)]
        h = tj.logs(roots, points, [v, a, zero])
        b = correction(h)
        rh = [(t + sum(y * z for y, z in zip(row, b))) % p for t, row in zip(h, A)]
        return rq, rh
    forms = []
    for deg in (2, 3):
        mons = monomials(deg)
        rows = []
        for v in product(range(deg + 1), repeat=4):
            if sum(v) != deg:
                continue
            rows.append([prod(v[i] for i in m) for m in mons] + jets(v)[deg - 2])
        rank, matrix = reduce_rows(rows, len(mons))
        assert rank == len(mons)
        forms += [(deg, list(q)) for q in zip(*[r[len(mons):] for r in matrix]) if any(q)]
    out = {}
    for degree in range(3, 6):
        mons = monomials(degree)
        rows = []
        for deg, f in forms:
            for m in monomials(degree - deg):
                row = [0] * len(mons)
                for term, val in zip(monomials(deg), f):
                    row[mons.index(tuple(sorted(m + term)))] = val
                rows.append(row)
        out[degree] = (reduce_rows(rows, len(mons))[0], len(mons))
    # residuals along the Latin tangent directions, directly
    w1, w2 = (1, p - 1, 0, 1), (0, 1, p - 1, 0)
    direct = []
    for s, t in [(1, 0), (0, 1), (1, 1), (2, 5), (7, 3)]:
        v = [(s * a + t * b) % p for a, b in zip(w1, w2)]
        rq, rh = jets(v)
        direct.append((any(rq), any(rh)))
    return pivot, out, direct


def main():
    rnd = Random(5)
    found = 0
    for _ in range(20000):
        al, be = rnd.randrange(1, p), rnd.randrange(1, p)
        ga = (1 - al - be) % p
        if len({al, be, ga}) < 3 or 0 in (al, be, ga):
            continue
        x0 = [al, be, ga, al]
        cells = [c % p for c in matrix4(x0, 1)]
        assert sorted(set(cells)) == sorted({al, be, ga})
        s = setup(x0)
        if s is None:
            continue
        roots, pts = s
        r = analyse(x0, roots, pts)
        if not r['pivot_ok']:
            continue
        w1, w2 = (1, p - 1, 0, 1), (0, 1, p - 1, 0)
        van = all(evalp(f, [(a * s_ + b * t_) % p for a, b in zip(w1, w2)]) == 0
                  for f in r['qs'] + r['gs'] for s_, t_ in [(1, 0), (0, 1), (1, 1), (3, 7), (5, 2)])
        # a transverse direction for contrast
        trans = any(evalp(f, (1, 0, 0, 0)) for f in r['qs'] + r['gs'])
        print('Latin point', x0, 'tangent rank', r['tangent_rank'], 'deg3', r['deg3'], 'deg4', r['deg4'], 'deg5', r['deg5'],
              '| residuals vanish on Latin tangent plane:', van, '| nonzero at (1,0,0,0):', trans)
        piv, ranks, direct = author_ranks(x0, roots, pts)
        print('   author code: pivot', piv, 'Macaulay ranks', ranks, 'residual nonzero along Latin directions (q,g):', direct)
        found += 1
        if found == 3:
            break
    # contrast: generic points with the author's code and the independent code
    rnd = Random(11)
    shown = 0
    for _ in range(20000):
        x0 = [rnd.randrange(p) for _ in range(4)]
        s = setup(x0)
        if s is None:
            continue
        r = analyse(x0, *s)
        if not r['pivot_ok']:
            continue
        print('generic point', x0, 'deg4', r['deg4'])
        shown += 1
        if shown == 3:
            break


if __name__ == '__main__':
    main()
