#!/usr/bin/env python3
"""Meet in the middle on two binary cube sections through a marked cross."""

import json
from itertools import combinations_with_replacement
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessFermatCycle import Q, cube_root
from WitnessRationalSupport import witness
from WitnessVaryingTrades import third


def setups(roots):
    u, v, w, e, f, z, h, i = roots
    return [
        ((e, f, w, h, u), (i, z, v)),
        ((f, e, w, i, v), (h, z, u)),
        ((h, i, z, e, u), (f, w, v)),
        ((i, h, z, f, v), (e, w, u)),
    ]


def section(P, Q):
    seeds = {P, P[::-1], Q, Q[::-1]}
    first = seeds | {third(A, B, -1) for A, B in combinations_with_replacement(sorted(seeds), 2)} - {None}
    points = first | {third(A, A, -1) for A in first} - {None}
    rhs = P[0]**3 + P[1]**3
    assert all(x**3 + y**3 == rhs for x, y in points)
    positive = {x:y for x,y in points if min(x,y) > 0}
    assert len(positive) == sum(min(A)>0 for A in points)
    return points, positive


def try_setup(cross, alternate):
    p, a, b, c, d = cross
    other, left_y, right_z = alternate
    S = p**3+a**3+b**3
    assert p**3+c**3+d**3 == S
    lp, left = section((p,d), (other,left_y))
    rp, right = section((p,b), (other,right_z))
    common = left.keys() & right.keys()
    result = dict(left=len(lp), right=len(rp), left_positive=len(left), right_positive=len(right),
                  matches=len(common), opens=0, known=0, cubes=0, controls=[])
    for x in sorted(common):
        y, z = left[x], right[x]
        T = x**3+a**3-d**3
        roots = (p,a,b,c,x,y,d,z)
        if min(roots) <= 0 or len(set(roots)) != 8 or T <= 0:
            continue
        values = ((p**3,a**3,b**3),(c**3,x**3,y**3),(d**3,z**3,T))
        assert all(sum(L) == S for L in (*values,*zip(*values)))
        result["opens"] += 1
        diag = cube_root(T)
        if diag is not None:
            result["cubes"] += 1
            if diag not in roots:
                witness(((p,a,b),(c,x,y),(d,z,diag)))
        if (x,y,z) == alternate:
            result["known"] += 1
            continue
        if diag is None:
            result["controls"].append(dict(roots=list(map(str,roots)), diagonal=str(T)))
    result["shared_x"] = list(map(str,sorted(common)))
    return result


def run():
    checkpoint = Path("WitnessVaryingTrades.enriched.jsonl")
    for row in checkpoint.read_text().splitlines():
        if not row.startswith("{"):
            continue
        item = json.loads(row)
        roots = tuple(map(Q,item["control"]["roots"]))
        for i, (cross, alternate) in enumerate(setups(roots)):
            print(json.dumps(dict(seed=item["seed"], block=i, **try_setup(cross,alternate))), flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    run()
