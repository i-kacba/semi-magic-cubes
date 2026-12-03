#!/usr/bin/env python3
"""Join distinct marked points from equal cube-difference classes."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessAnchoredOrbit import source_lines
from WitnessCoupledStepRatios import SYSTEMS, cube_root
from WitnessFixedColumnTranslate import LOWER, UPPER
from WitnessGapJoin import square
from WitnessRationalSupport import witness


PRIMES = (7, 13, 19, 31, 37, 43, 61, 67, 73, 79)


def reflect(p):
    return -p[1], -p[0]


def add(p, q):
    y, x = p
    a, b = q[0] - y, q[1] - x
    lead = a**3 - b**3
    if lead == 0:
        return None
    t = 3 * (y*y*a - x*x*b) / lead
    return reflect((y+t*a, x+t*b))


def signature(d):
    result = []
    for p in PRIMES:
        u, v = d, 0
        while u % p == 0:
            u //= p
            v += 1
        result.append((v % 3, pow(u, (p-1)//3, p)))
    return tuple(result)


def integral(coords):
    coords = tuple(map(Q, coords))
    den = lcm(*(x.denominator for x in coords))
    roots = tuple(int(den*x) for x in coords)
    div = gcd(*roots)
    return tuple(x//div for x in roots)


def marked_grids():
    yield 'published', ((72,165,618), (115,178,619), (51,162,None))
    yield 'published-secant', ((72,165,618), (115,178,619), (675,678,None))
    for num, (lo, hi, d, y, z) in SYSTEMS.items():
        yield f'R39-{num}', (lo, hi, (None, Q(y,d), Q(z,d)))
    r34 = json.loads(Path('WitnessFixedColumnTranslate.data.json').read_text())
    for name, (y, x, _) in r34['controls'].items():
        yield f'R34-{name}', (LOWER, UPPER, (x, y, None))
    for line in Path('WitnessTransposedSecants.controls.jsonl').read_text().splitlines():
        item = json.loads(line)
        y, x = item['control']['point']
        yield f"R35-{item['label']}", (*item['rows'], (x, y, None))
    for i, line in enumerate(Path('witness_search_eight_cube_examples.jsonl').read_text().splitlines(), 1):
        e = json.loads(line)['cells']
        yield f'corner-{i}', ((e['a'],e['c'],e['s']), (e['d'],e['b'],e['s2']), (e['u'],e['u2'],None))


def from_grid(grid):
    """Gather cubical rows and columns, including an isolated edge of a partial line."""
    grid = tuple(tuple(Q(x) if x is not None else x for x in line) for line in grid)
    eight = [x for line in grid for x in line if x is not None]
    assert len(eight) == len(set(eight)) == 8 and min(eight) > 0
    i, j = next((i,j) for i in range(3) for j in range(3) if grid[i][j] is None)
    i0, j0 = (i+1)%3, (j+1)%3
    missing = grid[i0][j]**3 + grid[i][j0]**3 - grid[i0][j0]**3
    assert missing > 0 and cube_root(missing) is None
    val = tuple(tuple(x**3 if x is not None else missing for x in line) for line in grid)
    assert all(val[r][c]+val[0][0] == val[0][c]+val[r][0] for r in range(3) for c in range(3))
    for row in (*grid,*zip(*grid)):
        yield integral(sorted(x for x in row if x is not None))


def inputs():
    entries = [(f'R44-{i}', row) for i,row in enumerate(source_lines())]
    for name, grid in marked_grids():
        entries.extend((name,line) for line in from_grid(grid))
    return entries


def gap_marks(entries):
    groups = defaultdict(list)
    for name, row in entries:
        for i,j in combinations(range(len(row)), 2):
            x,y = row[i],row[j]
            z = row[3-i-j] if len(row) == 3 else None
            D = y**3-x**3
            sig = signature(D)
            for d, group in groups[sig]:
                s = cube_root(Q(d,D))
                if s is not None:
                    break
            else:
                d,group,s = D,[],Q(1)
                groups[sig].append((d,group))
            group.append((name,(s*y,s*x),None if z is None else s*z))
    return [g for bucket in groups.values() for g in bucket]


def align(rosters, row):
    h, k = row[1]**3-row[0]**3, row[2]**3-row[0]**3
    key = k/h
    for base, known, added in rosters[key]:
        scale = cube_root(base/h)
        if scale is not None:
            return known, added, tuple(scale*x for x in row)
    known, added = set(), set()
    rosters[key].append((h, known, added))
    return known, added, row


def complete(grouped, entries):
    stats = Counter()
    rosters = defaultdict(list)
    for _, row in entries:
        if len(row) == 3:
            known, _, aligned = align(rosters, tuple(map(Q,row)))
            known.add(aligned)
    class_audit = []
    for D, marks in grouped:
        points = {p for _,p,_ in marks}
        if len(points) < 2:
            continue
        stats['productive_classes'] += 1
        operations = set()
        for p,q in combinations(sorted(points),2):
            for minus in (False,True):
                r = add(p, reflect(q) if minus else q)
                stats['chords'] += 1
                if r is None:
                    stats['infinite'] += 1
                    continue
                assert r[0]**3-r[1]**3 == D
                operations.add(min(r,reflect(r)))
        candidates = {q for r in operations for q in (r, reflect(r)) if min(q) > 0}
        tests = {(q, z**3-p[1]**3) for _,p,z in marks if z is not None for q in candidates}
        for q, offset in tests:
            forced = q[1]**3+offset
            if forced <= 0:
                continue
            stats['positive_trials'] += 1
            third = cube_root(forced)
            if third is None:
                continue
            new = tuple(sorted((*q,third)))
            known, added, aligned = align(rosters, new)
            if aligned in known:
                stats['known_returns'] += 1
            else:
                added.add(aligned)
        class_audit.append(dict(gap=str(D), marks=len(marks), points=len(points),
                                distinct_chord_outputs=len(operations)))
    for lists in rosters.values():
        for _,known,added in lists:
            stats['new_lines'] += len(added)
            for rows in combinations(sorted(known|added),3):
                if all(row in known for row in rows):
                    continue
                candidate = square(rows)
                values = tuple(tuple(v**3 for v in row) for row in candidate)
                assert len(set(map(sum, (*values, *zip(*values))))) == 1
                stats['joins'] += 1
                if min(sum(candidate,())) > 0 and len(set(sum(candidate,()))) == 9:
                    witness(candidate)
    return stats, class_audit


def main():
    entries = inputs()
    grouped = gap_marks(entries)
    stats, audit = complete(grouped, entries)
    print(json.dumps(dict(entries=len(entries), classes=len(grouped),
                          marks=sum(len(m) for _,m in grouped), stats=stats,
                          active=audit), sort_keys=True), flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    main()
