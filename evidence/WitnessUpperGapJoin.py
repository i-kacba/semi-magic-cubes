#!/usr/bin/env python3
"""Join the saved R32 rosters in the three placements using an upper row."""

import json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from WitnessGapJoin import cube_root, square, witness


PLACEMENTS = ((0, 1), (1, 0), (1, 1))


def load_roster():
    base = json.loads(Path("WitnessGapJoin.data.json").read_text())
    fresh = json.loads(Path("WitnessGapJoinFresh.scan.jsonl").read_text())
    return [entry for _, _, rows in base["shards"] for entry in rows] + [
        (fresh["seed"], fresh["roster"])
    ]


def pair_index(roster):
    indices = [defaultdict(set), defaultdict(set)]
    for _, pairs in roster:
        for a, b in combinations(pairs, 2):
            for side, index in enumerate(indices):
                index[Q(b[side], a[side])].add((Q(a[1-side], a[side]), Q(b[1-side], a[side])))
    return indices


def archive_index():
    data = json.loads(Path("WitnessTaxicabGraph.data.json").read_text())
    index = defaultdict(set)
    for u, row in data["graph"]:
        for v, w in row:
            if Q(v) > 1:
                index[Q(v)].add((Q(u), Q(w)))
    return index


def try_match(rows, i, j, hit):
    common, other = rows
    scale = common[i]
    first, second = (x * scale for x in hit)
    shift = first**3 - Q(scale)**3
    bottom = [Q(x)**3 + shift for x in common]
    assert bottom[i] == first**3 and bottom[j] == second**3
    cube_rows = [[Q(x)**3 for x in row] for row in rows]
    grid = square((*cube_rows, bottom))
    assert len(set(map(sum, (*grid, *zip(*grid))))) == 1
    k = 3 - i - j
    known = cube_rows[0] + cube_rows[1] + [bottom[i], bottom[j]]
    if min(known) <= 0 or len(set(known)) != 8:
        return None

    forced = bottom[k]
    root = cube_root(forced)
    if forced > 0 and forced not in known and root is not None:
        roots = [root] * 3
        roots[i], roots[j] = first, second
        witness(square((common, other, roots)))
    return str(forced)


def run():
    roster = load_roster()
    indices = pair_index(roster)
    archive = archive_index()
    queries, controls = [], []
    for b, pairs in roster:
        for triple in combinations(pairs, 3):
            endpoints = tuple(zip(*triple))
            for primary, secondary in PLACEMENTS:
                rows = (endpoints[primary], endpoints[1-primary])
                for i, j in combinations(range(3), 2):
                    key = Q(rows[0][j], rows[0][i])
                    matches = indices[secondary][key]
                    archived = archive[key] if primary and not secondary else set()
                    queries.append([b, primary, secondary, i, j, str(key),
                                    [[str(x), str(y)] for x, y in sorted(matches)],
                                    [[str(x), str(y)] for x, y in sorted(archived)]])
                    for hit in sorted(matches | archived):
                        forced = try_match(rows, i, j, hit)
                        if forced is not None:
                            controls.append([b, primary, secondary, i, j, list(map(str, hit)), forced])

    data = dict(queries=queries, controls=controls)
    Path("WitnessUpperGapJoin.data.json").write_text(json.dumps(data) + "\n")
    print(json.dumps(dict(gaps=len(roster), queries=len(queries),
                          matches=[sum(len(row[6]) for row in queries if row[1:3] == list(p))
                                   for p in PLACEMENTS],
                          archive_matches=sum(len(row[7]) for row in queries),
                          controls=len(controls))), flush=True)


if __name__ == "__main__":
    run()
