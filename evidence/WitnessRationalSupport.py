#!/usr/bin/env python3
"""Extend three fixed-sum rosters and match their nine-root supports exactly."""

import json
from collections import Counter, defaultdict
from itertools import chain, combinations
from math import gcd, lcm
from pathlib import Path

from WitnessFermatCycle import Q, add, cube_root, point, root_pair


def full_lines(grid):
    return {tuple(sorted(map(Q, line))) for line in [*grid, *zip(*grid)] if None not in line}


SEEDS = {
    "rank_two": (Q(549215659), full_lines(((72, 678, 619), (178, 618, 675), (None, 115, 165)))),
    "boyer": (Q(241801435), full_lines(((None, 72, 178), (115, 162, 618), (165, 619, 51)))),
    "fermat": (Q(1), {
        (Q(1, 9), Q(2, 3), Q(8, 9)),
        (Q(1, 2), Q(2, 3), Q(5, 6)),
        (Q(3, 19), Q(10, 19), Q(18, 19)),
    }),
}


def orbit_step(total, edges):
    stars = defaultdict(set)
    for edge in edges:
        for pivot in edge:
            x, y = (u for u in edge if u != pivot)
            stars[pivot].add(point(x, y))
    after = set(edges)
    for pivot, bases in stars.items():
        if total == 1:
            T = point(Q(1), -pivot)
            bases.add((T[0], -abs(T[1])))
        points = sorted(bases)
        doubles = {P: add(P, P) for P in points}
        moves = set(chain(doubles.values(), (add(doubles[P], P) for P in points)))
        for P, R in combinations(points, 2):
            for other in (R, (R[0], -R[1])):
                moves.update((add(P, other), add(doubles[P], other), add(add(other, other), P)))
        for move in moves:
            uv = root_pair(total - pivot**3, move)
            if uv is not None and min(uv) > 0 and len({*uv, pivot}) == 3:
                after.add(tuple(sorted((*uv, pivot))))
    return after


def peeled_roster(edges):
    counts = Counter(chain.from_iterable(edges))
    live = set(edges)
    removed = []
    while True:
        batch = sorted(e for e in live if any(counts[x] == 1 for x in e))
        if not batch:
            return removed, sorted(live)
        for edge in batch:
            live.remove(edge)
            counts.subtract(edge)
            removed.append(edge)


def witness(grid):
    roots = list(chain.from_iterable(grid))
    scale = lcm(*(x.denominator for x in roots))
    nums = [int(x * scale) for x in roots]
    d = gcd(*nums)
    a = [n // d for n in nums]
    grid = [a[:3], a[3:6], a[6:]]
    totals = [sum(x**3 for x in line) for line in [*grid, *zip(*grid)]]
    assert min(a) > 0 and len(set(a)) == 9 and len(set(totals)) == 1
    print(json.dumps(dict(witness_original_roots=grid, sum=totals[0])), flush=True)
    raise SystemExit(80)


def find_trade(core):
    support = defaultdict(list)
    matchings = 0
    for rows in combinations(core, 3):
        key = tuple(sorted(chain.from_iterable(rows)))
        if len(set(key)) != 9:
            continue
        matchings += 1
        for cols in support[key]:
            if set(rows).isdisjoint(cols):
                cells = [[set(r) & set(c) for c in cols] for r in rows]
                assert all(len(cell) == 1 for row in cells for cell in row)
                witness([[next(iter(cell)) for cell in row] for row in cells])
        support[key].append(rows)
    return matchings


def four_cycles(total, edges):
    star = defaultdict(set)
    for edge in edges:
        for r in edge:
            star[r].add(edge)
    neighbors = {e: set.union(*(star[r] for r in e)) - {e} for e in edges}
    seen = set()
    controls = []
    for A in sorted(edges):
        for B, D in combinations(sorted(neighbors[A]), 2):
            for C in sorted(neighbors[B] & neighbors[D]):
                key = frozenset((A, B, C, D))
                if len(key) != 4 or key in seen:
                    continue
                if set(A) & set(C) or set(B) & set(D):
                    continue
                seen.add(key)
                a, = set(A) & set(B)
                b, = set(A) & set(D)
                d, = set(C) & set(B)
                e, = set(C) & set(D)
                c, = set(A) - {a, b}
                f, = set(C) - {d, e}
                g, = set(B) - {a, d}
                h, = set(D) - {b, e}
                roots = (a, b, c, d, e, f, g, h)
                corner = total - f**3 - c**3
                assert len(set(roots)) == 8 and corner == total - g**3 - h**3
                if corner <= 0 or corner in {r**3 for r in roots}:
                    continue
                i = cube_root(corner)
                if i is not None:
                    witness((roots[:3], roots[3:6], (*roots[6:], i)))
                controls.append(dict(roots=list(map(str, roots)), corner=str(corner)))
    return len(seen), controls


def run():
    for name, (total, seeds) in SEEDS.items():
        first = orbit_step(total, seeds)
        edges = orbit_step(total, first)
        assert all(len(set(e)) == 3 and min(e) > 0 and sum(x**3 for x in e) == total for e in edges)
        peeled, core = peeled_roster(edges)
        matchings = find_trade(core)
        cycles, controls = four_cycles(total, edges)
        seed_cycles, seed_controls = four_cycles(total, seeds)
        known = {frozenset(c["roots"]) for c in seed_controls}
        new = [c for c in controls if frozenset(c["roots"]) not in known]
        print(json.dumps(dict(name=name, sum=str(total), seeds=len(seeds), round1=len(first),
                              round2=len(edges), core=len(core), matchings=matchings,
                              seed_cycles=seed_cycles, cycles=cycles, new_eight=new)), flush=True)
        output = dict(removed=[list(map(str,e)) for e in peeled], core=[list(map(str,e)) for e in core])
        Path(f"WitnessRationalSupport.{name}.json").write_text(json.dumps(output) + "\n")


if __name__ == "__main__":
    run()
