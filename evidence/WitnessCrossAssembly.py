#!/usr/bin/env python3
"""Reassemble compatible fully cubical rectangles and independent full axes."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import cube_root, marked_grids
from WitnessFixedStepTriples import SEEDS, move, trials
from WitnessGapJoin import square
from WitnessIndependentAxes import MODULI, EXTRA
from WitnessRationalSupport import witness
from WitnessRelaxedSteps import strips
from WitnessReverseHole import r47_strips


PAIRS = ((0,1),(0,2),(1,2))
MODULI = MODULI+EXTRA
CUBES = {p:{u**3%p for u in range(p)} for p in MODULI}


def transpose(rows):
    return tuple(zip(*rows))


def ordered(rows):
    rows = tuple(tuple(Q(x) if x is not None else None for x in line) for line in rows)
    hole = [(i,j) for i in range(3) for j in range(3) if rows[i][j] is None]
    assert len(hole)==1
    r,c = hole[0]
    i,j = (r+1)%3,(c+1)%3
    orbit = tuple(tuple(rows[a][b] for b in sorted(range(3),key=lambda k: rows[i][k]))
                  for a in sorted(range(3),key=lambda k: rows[k][j]))
    vals = [[None if x is None else x**3 for x in line] for line in rows]
    vals[r][c] = vals[r][j]+vals[i][c]-vals[i][j]
    assert all(v>0 for row in vals for v in row)
    assert len({v for row in vals for v in row})==9
    assert all(vals[a][b]+vals[i][j]==vals[a][j]+vals[i][b] for a,b in product(range(3),repeat=2))
    assert cube_root(vals[r][c]) is None
    return orbit


def canonical(rows):
    key = lambda a: tuple(x or Q(0) for row in a for x in row)
    s = min(x for row in rows for x in row if x is not None)
    normalized = tuple(tuple(x/s if x is not None else None for x in row) for row in rows)
    return min((normalized,transpose(normalized)),key=key)


def variant(rows, p):
    i,j,w,z,_,_ = p
    col = {i:w,j:z,3-i-j:None}
    return tuple((*r,col[k]) for k,r in enumerate(rows))


def inputs():
    left,right = [row for _,row in move(SEEDS[3056473])]
    old = [grid for _,grid in marked_grids()]
    old.extend((a,b,(*row,None)) for _,a,b,row,_ in r47_strips())
    old.extend(variant(r,p) for r in (left,right) for p in trials(r)[1])
    archive = {canonical(ordered(g)) for g in old}
    new = {}
    for i,j,ep,w,_,rows in strips(left,right):
        for r in rows:
            for p in sorted(trials(r)[1]):
                g = canonical(ordered(variant(r,p)))
                assert g not in new
                new[g] = (i,j,ep,w)
    assert len(new)==48
    return archive,new


def normalized(rows):
    s = rows[0][0]
    return tuple(tuple(x/s for x in r) for r in rows)


def rects(g):
    for i,j in PAIRS:
        for k,l in PAIRS:
            if any(g[a][b] is None for a,b in product((i,j),(k,l))):
                continue
            u,v = 3-i-j,3-k-l
            rows = tuple(tuple(g[a][b] for b in (k,l,v)) for a in (i,j,u))
            if rows[0][1]>rows[1][0]:
                rows = transpose(rows)
            a = rows[0][0]
            key = tuple(tuple(rows[s][t]/a for t in (0,1)) for s in (0,1))
            row = tuple(x/a for x in rows[2][:2]) if all(rows[2][:2]) else None
            col = tuple(rows[s][2]/a for s in (0,1)) if all(rows[s][2] for s in (0,1)) else None
            yield key,row,col


def bands(g):
    for rows in (g,transpose(g)):
        for i,j in PAIRS:
            if all((*rows[i],*rows[j])):
                yield normalized((rows[i],rows[j]))


def assemble(rect,row,col):
    g = ((*rect[0],col[0]),(*rect[1],col[1]),(*row,None))
    cubed = tuple(tuple(x**3 if x is not None else None for x in line) for line in g)
    n = cubed[2][0]+cubed[0][2]-1
    vals = (*cubed[0],*cubed[1],*cubed[2][:2],n)
    if min(vals)<=0 or len(set(vals))!=9:
        return None,n
    assert cubed[0][0]==1
    full = (cubed[0],cubed[1],(*cubed[2][:2],n))
    assert all(full[i][j]+1==full[i][0]+full[0][j] for i,j in product(range(3),repeat=2))
    arr = square(full)
    assert len({sum(r) for r in (*arr,*transpose(arr))})==1
    return g,n


def rect_join(old,new):
    history = old | set(new)
    buckets = defaultdict(list)
    for g in history:
        for k,r,c in rects(g):
            buckets[k].append((g,r,c,g in new))
    stats = Counter()
    seen = set()
    for k, entries in buckets.items():
        if not any(n for _,_,_,n in entries):
            continue
        for (g,r,_,a),(h,_,c,b) in product(entries,repeat=2):
            if g==h or not r or not c or not (a or b):
                continue
            stats["directed_joins"] += 1
            grid,n = assemble(k,r,c)
            if grid is None:
                stats["ineligible"] += 1
                continue
            key = canonical(ordered_with_hole(grid))
            if key in seen:
                stats["repeated"] += 1
                continue
            seen.add(key)
            z = cube_root(n)
            if z is not None:
                witness(square((grid[0],grid[1],(*grid[2][:2],z))))
            stats["old_grid" if key in history else "new_grid"] += 1
    return stats


def ordered_with_hole(g):
    return tuple(tuple(g[i][j] for j in sorted(range(3),key=lambda j:g[0][j]))
                 for i in sorted(range(3),key=lambda i:g[i][0]))


def axis_sets(new):
    axes = defaultdict(set)
    for g, label in new.items():
        for line in (*g,*transpose(g)):
            if all(line):
                axes[label].add(tuple(x/line[0] for x in line[1:]))
    return axes


def cross_root(a,b):
    p,q,r,s = a.numerator,a.denominator,b.numerator,b.denominator
    for m in MODULI:
        num = (p*s % m)**3 + (q*r % m)**3 - (q*s % m)**3
        if num%m not in CUBES[m]:
            return None
    return cube_root(a**3+b**3-1)


def axes_join(new):
    axes = axis_sets(new)
    stats = Counter()
    seen = set()
    for (i,j),w in product(PAIRS,(Q(1,2),Q(1,3))):
        for a,b in product(sorted(axes[i,j,0,w]),sorted(axes[i,j,1,w])):
            stats["axis_pairs"] += 1
            if a==b:
                continue
            key = tuple(sorted((a,b)))
            if key in seen:
                continue
            seen.add(key)
            x,y = ((Q(1),*t) for t in key)
            g = tuple(tuple(v**3+u**3-1 for u in x) for v in y)
            cells = [v for line in g for v in line]
            if len(set(cells))<9:
                continue
            stats["distinct_values"] += 1
            roots = (x, (y[1],*(cross_root(a,y[1]) for a in x[1:])),
                     (y[2],*(cross_root(a,y[2]) for a in x[1:])))
            n = sum(v is not None for line in roots for v in line)
            stats[f"{n}_cubes"] += 1
            if n==9:
                witness(square(roots))
            if n==8:
                arr = square(g)
                assert len({sum(r) for r in (*arr,*transpose(arr))})==1
    return stats


def main():
    old,new = inputs()
    old_rect = {k for g in old for k,_,_ in rects(g)}
    new_rect = {k for g in new for k,_,_ in rects(g)}
    old_band = {k for g in old for k in bands(g)}
    new_band = {k for g in new for k in bands(g)}
    print(json.dumps(dict(old_grids=len(old),new_grids=len(new),grid_overlap=len(old&set(new)),
                          rectangles=[len(old_rect),len(new_rect),len(old_rect&new_rect)],
                          bands=[len(old_band),len(new_band),len(old_band&new_band)])),flush=True)
    direct = rect_join(old,new)
    print(json.dumps(dict(rect_join=direct)),flush=True)
    if direct["new_grid"]==0:
        print(json.dumps(dict(cross=axes_join(new))),flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    main()
