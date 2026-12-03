#!/usr/bin/env python3
"""Join positive projective two-gap rows after forgetting the old cube scale."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessProjectiveShift import O, gaps, normalized, secant, value
from WitnessRationalSupport import witness
from WitnessShiftProductWords import residual, small_obstruction


def tangent(H, K, p):
    weights = K-H, -K, H
    d = Q(0), H*p[2]**2, K*p[1]**2
    constant = value(weights, d)
    linear = 3*sum(w*x*y*y for w,x,y in zip(weights,p,d,strict=True))
    return normalized(tuple(constant*x-linear*y for x,y in zip(p,d,strict=True)))


def starts(band):
    H, K = gaps(band[0])
    assert gaps(band[1]) == (H,K) and 0 < H < K
    weights = K-H, -K, H

    def chord(p,q):
        return secant(weights,p,q) if None not in (p,q) else None

    def touch(p):
        return tangent(H,K,p) if p is not None else None

    P, R = map(normalized,band)
    U, V = chord(touch(P),R), chord(touch(R),P)
    anchors = (P,R,U,V)
    out = [('2P-Q',U),('2Q-P',V)]
    for name,p in zip(('P','Q','U','V'),anchors,strict=True):
        out.extend(((f'2{name}-O',chord(touch(p),O)),(f'2O-{name}',chord(touch(O),p))))
    out.append(('P+Q',chord(O,chord(P,R))))
    stats = Counter(labels=len(out))
    records = []
    seen = set()
    for name, ray in out:
        if ray is None:
            continue
        assert value(weights,ray) == 0
        stats['defined'] += 1
        x,y,z = ray
        if not (x == 1 and 1 < y < z) or ray in (P,R):
            continue
        stats['positive_new_labels'] += 1
        if ray in seen:
            continue
        seen.add(ray)
        d,e = gaps(ray)
        assert e/d == K/H
        stats['positive_distinct'] += 1
        records.append((name, ray, d, e/d, H/d))
    return records, stats


def replay_r77(band, rayset):
    H, K = gaps(band[0])
    P, R = [(row[0]**3,prod(row)) for row in band]
    starts = set()
    labels = 0
    for O0 in ((Q(0),Q(0)),(-H,Q(0)),(-K,Q(0))):
        def neg(p):
            return residual(H,K,O0,p) if p is not None else None

        def add(p,q):
            return neg(residual(H,K,p,q)) if None not in (p,q) else None

        for p,q in ((P,R),(R,P)):
            for a in (p,add(p,p)):
                for b in (q,neg(q)):
                    s = add(a,b)
                    if s is None or s[0] <= 0 or s[0] in (P[0],R[0]):
                        continue
                    t = s[0]
                    br, cr = cube_root((t+H)/t), cube_root((t+K)/t)
                    if br is not None and cr is not None:
                        labels += 1
                        starts.add(t)
                        assert t in rayset, 'R77 common-class start absent from R78 generator'
    return dict(labels=labels,starts=len(starts))


def join(roster):
    groups = defaultdict(list)
    by_shape = Counter()
    control = None
    for band,label,ray,d,rho,t in roster:
        by_shape[rho] += 1
        for group in groups[rho]:
            E = group[0][3]
            root = cube_root(E/d)
            if root is None:
                continue
            row = tuple(root*x for x in ray)
            assert gaps(row) == (E,rho*E)
            group.append((band,label,row,d))
            break
        else:
            groups[rho].append([(band,label,ray,d)])
    for group in (g for bucket in groups.values() for g in bucket):
        for trial in combinations(group,3):
            rows = tuple(r[2] for r in trial)
            if len({x for row in rows for x in row}) == 9:
                witness(square(rows))
        if len(group) > 1:
            control = [(b,label) for b,label,_,_ in group]
    return dict(shapes=len(groups),classes=sum(map(len,groups.values())),
                shape_max=max(by_shape.values(),default=0),
                class_max=max((len(g) for L in groups.values() for g in L),default=0),
                shared_class_control=control)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    roster = []
    for i, item in enumerate(map(json.loads, Path(argv[1]).read_text().splitlines())):
        if 'band' not in item:
            continue
        band = tuple(tuple(map(Q,row)) for row in item['band'])
        records, stats = starts(band)
        old = replay_r77(band,{t for _,_,_,_,t in records})
        roster.extend((i,*record) for record in records)
        controls = {}
        if i == 0:
            by_label = {name: d for name,_,d,_,_ in records}
            for b in ('2Q-P','2Q-O'):
                controls[b] = small_obstruction(by_label['2P-Q']/by_label[b])
        print(json.dumps(dict(band=i, counts=stats, r77=old, pair_controls=controls,
                              labels=[n for n,_,_,_,_ in records],
                              obstructions={n:small_obstruction(t) for n,_,_,_,t in records}),
                         sort_keys=True),flush=True)
    print(json.dumps(dict(total=join(roster)),sort_keys=True),flush=True)
