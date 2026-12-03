#!/usr/bin/env python3
"""Join positive discriminant branches before choosing one cube-value scale."""

import argparse
import json
from collections import defaultdict
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

from WitnessCoupledStepRatios import SYSTEMS, cube_root, slope
from WitnessGapJoin import square
from WitnessParabolicResidual import quartic, scale_at
from WitnessRationalSupport import witness


def profiles(H, K, marks, old, fresh):
    seen = set()
    out = []
    for row in marks:
        p, q = slope(row)
        ratio = Q(p, q)
        step = row[1]-row[0]
        out.append((ratio, Q(row[0], step), Q(step**3)))
        seen.add(ratio)
    for point in (*old, *fresh):
        if "scale" not in point:
            continue
        ratio = Q(point["r"])
        if ratio in seen:
            continue
        D = quartic(H, K, ratio)
        ordinate = Q(isqrt(D.numerator), isqrt(D.denominator))
        assert ordinate**2 == D
        u, value = scale_at(H, K, ratio, ordinate)
        assert value == Q(point["scale"])
        seen.add(ratio)
        out.append((ratio, u, value))
    return out


def starts(lines, offsets):
    result = defaultdict(list)
    for ratio, u, tau in lines:
        first = tau*u**3
        for i, gap in enumerate(offsets):
            if first > gap:
                result[first-gap].append((i, ratio, u, tau))
    return result


def scan(index):
    previous = [json.loads(Path(f"{name}.{index}.scan.jsonl").read_text())
                for name in ("WitnessParabolicResidual", "WitnessThreePointParabolas")]
    lo, hi, d, y, z = SYSTEMS[index]
    lo, hi = tuple(a*d for a in lo), tuple(a*d for a in hi)
    H, K = (lo[j]**3-lo[0]**3 for j in (1, 2))
    V, W = hi[0]**3-lo[0]**3, y**3-lo[1]**3
    R, C = (0, V, W), (0, H, K)
    rows = profiles(H, K, (lo, hi), previous[0]["rows"], previous[1]["rows"]["tested"])
    cols = profiles(V, W, ((lo[1], hi[1], y), (lo[2], hi[2], z)),
                    previous[0]["cols"], previous[1]["cols"]["tested"])
    left, right = starts(rows, R), starts(cols, C)
    for name, entries in (("row", rows), ("column", cols)):
        print(json.dumps(dict(axis=name, profiles=[[str(r), str(u), str(tau)] for r, u, tau in entries])),
              flush=True)

    choices = []
    for T in sorted(left.keys() & right.keys()):
        for i, h, uh, sh in left[T]:
            for j, v, uv, sv in right[T]:
                shared = T+R[i]+C[j]
                ysteps, xsteps = (0, 1, 1+v), (0, 1, 1+h)
                assert shared == sh*(uh+xsteps[j])**3 == sv*(uv+ysteps[i])**3
                assert cube_root(sh/sv) is not None
                vals = tuple(tuple((T+r+c)/shared for c in C) for r in R)
                assert min(sum(vals, ())) > 0
                distinct = len(set(sum(vals, ()))) == 9
                forced = [(m,n,vals[m][n],cube_root(vals[m][n])) for m in range(3) for n in range(3)
                          if m != i and n != j]
                grid = square(vals)
                assert len(set(map(sum, (*grid, *zip(*grid))))) == 1
                roots = tuple(tuple(cube_root(v) for v in row) for row in vals)
                assert all(roots[m][n] is not None for m in range(3) for n in range(3)
                           if m == i or n == j)
                choices.append(dict(base=str(T), label=[i,j], shared=str(shared),
                                    row_ratio=str(h), col_ratio=str(v), same_class=True,
                                    old_scale=cube_root(shared) is not None, distinct=distinct,
                                    forced=[[m,n,str(v),u is not None] for m,n,v,u in forced]))
                if distinct and all(u is not None for _, _, _, u in forced):
                    witness(square(roots))

    print(json.dumps(dict(system=index, row_profiles=len(rows), col_profiles=len(cols),
                          row_labels=sum(map(len, left.values())), col_labels=sum(map(len, right.values())),
                          matches=choices)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("system", type=int, choices=SYSTEMS)
    scan(parser.parse_args().system)
