#!/usr/bin/env python3
"""Generate off-diagonal pairs before testing the two remaining cubes."""

import json
from itertools import product
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCrossSections import setups
from WitnessFermatCycle import Q, cube_root
from WitnessRationalSupport import witness
from WitnessVaryingTrades import third


def reflect(point):
    a,b = point
    return -b,-a


def generated(anchor, first_seed, second_seed):
    base = {anchor,first_seed,second_seed}
    seeds = base | {reflect(p) for p in base}
    first = seeds | ({third(p,q,1) for p,q in product(seeds,repeat=2)} - {None})
    terminal = {third(p,q,1) for p,q in product((anchor,reflect(anchor)),first)} - {None}
    return first, first | terminal


def try_setup(cross, alternate):
    p,a,b,c,d = cross
    other,left_y,right_z = alternate
    S = p**3+a**3+b**3
    assert S == p**3+c**3+d**3
    first, points = generated((a,c),(d,b),(left_y,right_z))
    result = dict(first=len(first),points=len(points),positive=0,positive_x3=0,
                  cubes_x=0,opens=0,known=0,cubes_t=0,lifts=[],controls=[])
    for y,z in sorted(points):
        assert y**3-z**3 == a**3-c**3
        if min(y,z)<=0:
            continue
        result["positive"] += 1
        X = S-c**3-y**3
        assert X == S-a**3-z**3
        if X<=0:
            continue
        result["positive_x3"] += 1
        x = cube_root(X)
        if x is None:
            continue
        result["cubes_x"] += 1
        result["lifts"].append([str(y),str(z),str(x)])
        roots = (p,a,b,c,x,y,d,z)
        T = X+a**3-d**3
        if min(roots)<=0 or len(set(roots)) != 8 or T<=0:
            continue
        values = ((p**3,a**3,b**3),(c**3,X,y**3),(d**3,z**3,T))
        assert all(sum(L)==S for L in (*values,*zip(*values)))
        result["opens"] += 1
        t = cube_root(T)
        if t is not None:
            result["cubes_t"] += 1
            if t not in roots:
                witness(((p,a,b),(c,x,y),(d,z,t)))
        if (x,y,z) == alternate:
            result["known"] += 1
        elif t is None:
            result["controls"].append(dict(roots=list(map(str,roots)),diagonal=str(T)))
    return result


def run():
    checkpoint = Path("WitnessVaryingTrades.enriched.jsonl")
    for row in checkpoint.read_text().splitlines():
        if not row.startswith("{"):
            continue
        item = json.loads(row)
        roots = tuple(map(Q,item["control"]["roots"]))
        for i,(cross,alternate) in enumerate(setups(roots)):
            print(json.dumps(dict(seed=item["seed"],block=i,**try_setup(cross,alternate))),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    run()
