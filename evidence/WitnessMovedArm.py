#!/usr/bin/env python3
"""Move the missing cell of the R50 control along either of its incident axes."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import cube_root, integral
from WitnessDoubleArm import OLD_HEIGHT, PRIMES
from WitnessGapJoin import square
from WitnessMixedDoubles import add_finite, signed
from WitnessRationalSupport import witness
from WitnessReverseHole import r47_strips


LABELS = ((0, 2, 1), (1, 2, 0))
NONZERO_CUBES = {p: {r**3 % p for r in range(1, p)} for p in PRIMES}


def signed_sums(p, q):
    return {r for t in signed(q) for r in signed(add_finite(p, t))}


def orbits(a, b):
    marks = {a, b}
    first = set().union(*(signed_sums(p, q) for p, q in product(marks, repeat=2)))
    first.difference_update(marks)
    second = set().union(*(signed_sums(p, q) for p, q in product(marks, first)))
    return first, second - first - marks


def known_gaps():
    old = {Q(json.loads(line)['gap']) for line in
           Path('WitnessCubeClassJoin.groups.jsonl').read_text().splitlines()}
    for _, top, lower, _, _ in r47_strips():
        old.update(abs(top[j]**3 - top[i]**3) for i, j in ((0, 1), (0, 2), (1, 2)))
        for k in (0, 1):
            i, j = sorted((k, 2), key=top.__getitem__)
            a, b, d, e = top[i], top[j], lower[i], lower[j]
            if max((b/a).denominator, (e/a).denominator) > OLD_HEIGHT:
                old.update((b**3-a**3, d**3-a**3))
    return old


def from_control(sample):
    p, q = (tuple(map(Q, sample[key])) for key in ('bottom', 'right'))
    top, lower = (tuple(map(Q, sample[key])) for key in ('top', 'lower'))
    i, j = sorted((sample['index'], 2), key=top.__getitem__)
    a, b, d, e = top[i], top[j], lower[i], lower[j]
    return (a, b, q[1]), (d, e, q[0]), (p[1], p[0], None)


def split_unit(n, prime):
    order = 0
    while n % prime == 0:
        n //= prime
        order += 1
    return order, n % prime


def local_data(q, prime):
    n_order, n = split_unit(q.numerator, prime)
    d_order, d = split_unit(q.denominator, prime)
    return n_order-d_order, n*pow(d, -1, prime) % prime


def locally_cubic(data, prime):
    order, unit = data
    return order % 3 == 0 and unit in NONZERO_CUBES[prime]


def run():
    report = json.loads(Path('WitnessDoubleArm.scan.jsonl').read_text())['sample']
    old_missing = Q(report['ninth'])
    grid = from_control(report)
    old = known_gaps()
    old_local = {prime: local_data(old_missing, prime) for prime in PRIMES}
    assert all(locally_cubic(values, prime) for prime, values in old_local.items())
    charts = []
    saved = None
    locally_admissible = None
    tested_shapes = set()
    for transpose, lines in enumerate((grid, tuple(zip(*grid)))):
        a, b = lines[:2]
        for u, v, k in LABELS:
            i, j = (u, v) if a[u] < a[v] else (v, u)
            gap, offset = a[j]**3-a[i]**3, a[k]**3-a[i]**3
            assert b[j]**3-b[i]**3 == gap and b[k]**3-b[i]**3 == offset
            classes = sum(cube_root(gap/d) is not None for d in old)
            first, second = orbits((a[j], a[i]), (b[j], b[i]))
            stats = Counter()
            for round_number, points in enumerate((first, second), 1):
                for y, x in sorted(points):
                    assert y**3-x**3 == gap
                    if min(x, y) <= 0:
                        continue
                    stats['positive_pairs'] += 1
                    stats[f'round_{round_number}'] += 1
                    n = x**3+offset
                    roots = (*a,*b,x,y)
                    if n <= 0 or len(set(roots)) != 8 or n in {r**3 for r in roots}:
                        continue
                    stats['eligible'] += 1
                    partial = [None]*3
                    partial[i], partial[j] = x, y
                    representation = tuple(sorted(integral(roots)))
                    tested_shapes.add(representation)
                    z = cube_root(n)
                    if z is not None:
                        partial[k] = z
                        witness(square((a,b,tuple(partial))))
                    local = {prime: local_data(n, prime) for prime in PRIMES}
                    fail = [prime for prime, values in local.items()
                            if not locally_cubic(values, prime)]
                    stats['all_local'] += not fail
                    stats['fails_at_37'] += 37 in fail
                    unit_fail = [prime for prime in fail
                                 if local[prime][0] == 0 and n.denominator % prime != 0]
                    record = dict(
                        transpose=transpose, label=(u,v,k), ordered=(i,j,k),
                        round=round_number, point=list(map(str,(y,x))), ninth=str(n), local=local)
                    if unit_fail and (saved is None or max(representation) < saved[0]):
                        prime = unit_fail[0]
                        saved = (max(representation),
                                 dict(record, prime=prime, residue=local[prime][1]))
                    if not fail:
                        locally_admissible = record
            charts.append(dict(transpose=transpose, label=(u,v,k), ordered=(i,j,k),
                               gap=str(gap), same_class_old=classes, first=len(first),
                               second=len(second), stats=stats))
    print(json.dumps(dict(old_gaps=len(old), old_ninth=str(old_missing),
                          old_local=old_local, charts=charts,
                          distinct_eight_root_sets=len(tested_shapes),
                          sample=saved[1] if saved else None,
                          locally_admissible=locally_admissible)), flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    run()

