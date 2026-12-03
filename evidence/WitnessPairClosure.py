#!/usr/bin/env python3
"""Complete all unjoined pairs in each of the 32 R24 rational rosters."""

import json
from itertools import chain, combinations, product
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessFermatCycle import Q, cube_root
from WitnessRationalSupport import find_trade, four_cycles, full_lines, peeled_roster
from WitnessVaryingTrades import SEEDS, diagonal_pairs, enrich


def r24_rosters(seed):
    u, v, w, e, f, z, h, i = map(Q, seed)
    rosters = {}
    for (a, d), (b, c) in product(diagonal_pairs((e, i)), diagonal_pairs((f, h))):
        members = (u, v, w, a, b, z, c, d)
        total = w**3 + a**3 + b**3
        if min(members) <= 0 or len(set(members)) != 8 or total <= u**3 + v**3:
            continue
        grid = ((None, u, v), (w, a, b), (z, c, d))
        lines = full_lines(grid) | enrich(grid, total)
        assert all(min(edge) > 0 and len(set(edge)) == 3 and sum(x**3 for x in edge) == total
                   for edge in lines)
        assert total not in rosters
        rosters[total] = lines
    return rosters


def close_pairs(total, lines):
    known = sorted(set(chain.from_iterable(lines)))
    joined = {pair for edge in lines for pair in combinations(sorted(edge), 2)}
    checked = positive = 0
    added = set()
    for u, v in combinations(known, 2):
        if (u, v) in joined:
            continue
        checked += 1
        value = total - u**3 - v**3
        if value <= 0:
            continue
        positive += 1
        w = cube_root(value)
        if w is not None and w not in (u, v):
            edge = tuple(sorted((u, v, w)))
            assert edge not in lines and sum(x**3 for x in edge) == total
            added.add(edge)
    controls = []
    if added:
        expanded = lines | added
        _, core = peeled_roster(expanded)
        find_trade(core)
        _, before = four_cycles(total, lines)
        _, after = four_cycles(total, expanded)
        old = {frozenset(c["roots"]) for c in before}
        controls = [c for c in after if frozenset(c["roots"]) not in old]
    return dict(sum=str(total), lines=len(lines), known=len(known), tested=checked,
                positive=positive, new_lines=[list(map(str, edge)) for edge in sorted(added)],
                new_eight=controls)


def run():
    checkpoint = {item["seed"]: item for item in
                  (json.loads(row) for row in Path("WitnessVaryingTrades.enriched.jsonl")
                   .read_text().splitlines() if row.startswith("{"))}
    for name, seed in SEEDS.items():
        rosters = r24_rosters(seed)
        assert len(rosters) == checkpoint[name]["sums"]
        assert sum(map(len, rosters.values())) == checkpoint[name]["triples"]
        results = [close_pairs(s, lines) for s, lines in sorted(rosters.items())]
        print(json.dumps(dict(seed=name, rosters=len(rosters),
                              lines=sum(row["lines"] for row in results),
                              tested=sum(row["tested"] for row in results),
                              positive=sum(row["positive"] for row in results),
                              new_lines=sum(len(row["new_lines"]) for row in results),
                              new_eight=sum(len(row["new_eight"]) for row in results),
                              results=results)), flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    run()
