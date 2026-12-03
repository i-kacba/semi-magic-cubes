#!/usr/bin/env python3
"""Projective secants on the fourth quotient of a two-shift curve."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import cube_root
from WitnessGapJoin import square
from WitnessMixedDoubles import marked_classes
from WitnessMovedArm import from_control
from WitnessRationalSupport import witness


GAPS = (6095719, 170548651, 336080323)
O = (Q(1), Q(1), Q(1))


def gaps(row):
    x, y, z = row
    return y**3-x**3, z**3-x**3


def catalogue():
    for gap, entries in marked_classes():
        if gap not in GAPS:
            continue
        p, q = sorted({point for point, _ in entries})[:2]
        upper = {z for point, z in entries if point == p and z is not None}
        lower = {z for point, z in entries if point == q and z is not None}
        for e, f in product(sorted(upper), sorted(lower)):
            a, b = tuple(sorted((*p, e))), tuple(sorted((*q, f)))
            if gaps(a) == gaps(b) and len(set(a+b)) == 6:
                yield str(gap), a, b, (p, q, e, f)


def cases():
    r50 = json.loads(Path('WitnessDoubleArm.scan.jsonl').read_text())['sample']
    grid = from_control(r50)
    r51 = json.loads(Path('WitnessMovedArm.scan.jsonl').read_text())
    for name in ('sample', 'locally_admissible'):
        a, b, _ = tuple(zip(*grid)) if r51[name]['transpose'] else grid
        yield name, tuple(sorted(a)), tuple(sorted(b)), None
    yield from catalogue()


def normalized(r):
    for x in r:
        if x:
            return tuple(y/x for y in r)


def value(weights, r):
    return sum(w*x**3 for w,x in zip(weights,r))


def secant(weights, p, q):
    a = sum(w*x*x*y for w,x,y in zip(weights,p,q))
    b = sum(w*x*y*y for w,x,y in zip(weights,p,q))
    return normalized(tuple(b*x-a*y for x,y in zip(p,q)))


def stage(weights, points):
    return {r for p,q in combinations(sorted(points),2)
            if (r := secant(weights,p,q)) is not None} - points


def run():
    output = []
    used_shapes = set()
    for name, first, second, source in cases():
        d,e = gaps(first)
        assert 0<d<e and gaps(second) == (d,e) and len(set(first+second)) == 6
        if any(e/d == E/D and cube_root(d/D) is not None for D,E in used_shapes):
            raise ValueError(f'repeated shape {name}')
        used_shapes.add((d,e))
        weights = (e-d,-e,d)
        p,q = normalized(first),normalized(second)
        seeds = {O,p,q}
        assert len(seeds) == 3 and (p[1]-1)*(q[2]-1) != (q[1]-1)*(p[2]-1)
        assert all(value(weights,r) == 0 for r in seeds)
        first_stage = stage(weights,seeds)
        second_stage = stage(weights,seeds | first_stage)
        stats = Counter()
        controls = []
        for phase, results in enumerate((first_stage,second_stage),1):
            for x,y,z in sorted(results):
                assert value(weights,(x,y,z)) == 0
                if x != 1 or not 1<y<z:
                    continue
                stats['positive'] += 1
                scale = d/(y**3-1)
                root = cube_root(scale)
                if root is not None:
                    third = (root,root*y,root*z)
                    assert gaps(third) == (d,e)
                    if len(set(first+second+third)) == 9:
                        witness(square((first,second,third)))
                    stats['repeated_cube_lift'] += 1
                else:
                    controls.append((max(scale.numerator,scale.denominator),phase,(x,y,z),scale))
        result = dict(name=name, first=list(map(str,first)), second=list(map(str,second)),
                      stages=[len(first_stage),len(second_stage)], stats=stats)
        if source is not None:
            p,q,z,w = source
            result['source'] = [list(map(str,p)),list(map(str,q)),str(z),str(w)]
        if controls:
            _,phase,point,scale = min(controls)
            result['smallest_failed_scale'] = dict(stage=phase,point=list(map(str,point)),scale=str(scale))
        output.append(result)
    print(json.dumps(output),flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    run()

