#!/usr/bin/env python3
"""Complete R24 crosses by mixed chords on their diagonal difference curve."""

import json
from itertools import product
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessFermatCycle import Q, cube_root
from WitnessRationalSupport import witness
from WitnessVaryingTrades import third


def reflect(point):
    a, b = point
    return -b, -a


def diagonal_points(P, Q):
    points = set()
    for R in (Q, reflect(Q)):
        middle = third(P, R, 1)
        if middle is None:
            continue
        doubled = third(middle, middle, 1)
        if doubled is None:
            continue
        for endpoint in (P, R):
            point = third(doubled, endpoint, 1)
            if point is not None:
                points.update((point, reflect(point)))
    return sorted(points)


def placements(p, a, b, c, d):
    for (a0, b0), (c0, d0) in product(((a, b), (b, a)), ((c, d), (d, c))):
        yield p, a0, b0, c0, d0


def cross_blocks(roots):
    u, v, w, e, f, z, h, i = roots
    return [(e, w, f, u, h), (f, w, e, v, i), (h, z, i, u, e), (i, z, h, v, f)]


def try_cross(cross, seen):
    p, a, b, c, d = cross
    S = p**3+a**3+b**3
    assert S == p**3+c**3+d**3
    result = dict(points=0, positive=0, open=0, one_cube=0, two_cubes=0, controls=[])
    for x, t in diagonal_points((d, a), (b, c)):
        assert t**3-x**3 == a**3-d**3
        result["points"] += 1
        if min(x, t) <= 0:
            continue
        result["positive"] += 1
        known = {p, a, b, c, d, x, t}
        Y, Z = S-c**3-x**3, S-a**3-x**3
        if len(known) != 7 or min(Y, Z) <= 0:
            continue
        result["open"] += 1
        y, z = cube_root(Y), cube_root(Z)
        yy = y if y is not None else Y
        zz = z if z is not None else Z
        values = ((p**3, a**3, b**3), (c**3, x**3, Y), (d**3, Z, t**3))
        assert all(sum(L) == S for L in (*values, *zip(*values)))
        if y is not None and z is not None:
            result["two_cubes"] += 1
            if len(known | {y, z}) == 9:
                witness(((p, a, b), (c, x, y), (d, z, t)))
        if (y is None) == (z is None):
            continue
        result["one_cube"] += 1
        extra, missing = (z, Y) if y is None else (y, Z)
        if extra in known or missing in {r**3 for r in known | {extra}}:
            continue
        support = frozenset(known | {extra}), missing
        if support not in seen:
            seen.add(support)
            result["controls"].append(dict(
                cross=list(map(str, cross)), diagonal=[str(x), str(t)],
                roots=[str(yy), str(zz)], missing="y" if y is None else "z",
                corner=str(missing)))
    return result


def run():
    checkpoint = Path("WitnessVaryingTrades.enriched.jsonl")
    for record in (json.loads(row) for row in checkpoint.read_text().splitlines() if row.startswith("{")):
        roots = tuple(map(Q, record["control"]["roots"]))
        assert len(set(roots)) == 8 and min(roots) > 0
        seen = set()
        for i, block in enumerate(cross_blocks(roots)):
            stats = [try_cross(cross, seen) for cross in placements(*block)]
            summary = {k: sum(row[k] for row in stats) for k in stats[0] if k != "controls"}
            controls = [control for row in stats for control in row["controls"]]
            print(json.dumps(dict(seed=record["seed"], block=i, placements=len(stats),
                                  **summary, controls=controls)), flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    run()
