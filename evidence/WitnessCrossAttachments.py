#!/usr/bin/env python3
"""Screen mixed secants from the extra R24 representations at both anchors."""

import json
from itertools import product
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCrossSections import section, setups
from WitnessFermatCycle import Q, cube_root
from WitnessRationalSupport import full_lines, witness
from WitnessVaryingTrades import enrich, third


def expanded(core, extra, pivot, marks):
    P, R = core
    before, _ = section(P,R)
    alternative = {tuple(x for x in edge if x != pivot) for edge in extra if pivot in edge}
    oriented = alternative | {pair[::-1] for pair in alternative}
    marked = {P,P[::-1],R,R[::-1]}
    generated = oriented | {third(A,B,-1) for A,B in product(marked,oriented)} - {None}
    points = before | generated
    assert all(x**3+y**3 == P[0]**3+P[1]**3 for x,y in points)
    eligible = {x:y for x,y in points if min(x,y) > 0 and x not in marks}
    assert len(eligible) == sum(min(p)>0 and p[0] not in marks for p in points)
    return len(alternative),len(points),eligible


def key(x):
    return abs(x.numerator)%65521, x.denominator%65519


def trial(cross, alternate, extra):
    p,a,b,c,d = cross
    other,left_y,right_z = alternate
    S = p**3+a**3+b**3
    assert S == p**3+c**3+d**3
    nl,pl,left = expanded(((p,d),(other,left_y)),extra,c,{p,other})
    nr,pr,right = expanded(((p,b),(other,right_z)),extra,a,{p,other})
    right_index = {}
    for x,z in right.items():
        right_index.setdefault(key(x),[]).append((x,z))
    out = dict(left_attachments=nl,right_attachments=nr,left=pl,right=pr,
               left_eligible=len(left),right_eligible=len(right),screen=0,matches=0,
               opens=0,cubes=0,controls=[])
    for x,y in left.items():
        for xx,z in right_index.get(key(x),()):
            out["screen"] += 1
            if x != xx:
                continue
            out["matches"] += 1
            T = x**3+a**3-d**3
            roots = (p,a,b,c,x,y,d,z)
            if min(roots)<=0 or len(set(roots)) != 8 or T<=0:
                continue
            out["opens"] += 1
            values = ((p**3,a**3,b**3),(c**3,x**3,y**3),(d**3,z**3,T))
            assert all(sum(line)==S for line in (*values,*zip(*values)))
            t = cube_root(T)
            if t is None:
                out["controls"].append(dict(roots=list(map(str,roots)),diagonal=str(T)))
            else:
                out["cubes"] += 1
                if t not in roots:
                    witness(((p,a,b),(c,x,y),(d,z,t)))
    return out


def run():
    checkpoint = Path("WitnessVaryingTrades.enriched.jsonl")
    for row in checkpoint.read_text().splitlines():
        if not row.startswith("{"):
            continue
        item = json.loads(row)
        roots = tuple(map(Q,item["control"]["roots"]))
        u,v,w,e,f,z,h,i = roots
        grid = ((None,u,v),(w,e,f),(z,h,i))
        S = w**3+e**3+f**3
        extra = enrich(grid,S) - full_lines(grid)
        for k,(cross,alternate) in enumerate(setups(roots)):
            print(json.dumps(dict(seed=item["seed"],block=k,**trial(cross,alternate,extra))),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    run()
