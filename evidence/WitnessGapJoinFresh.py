#!/usr/bin/env python3
"""Find a seed beyond the archived cutoff and join against the cached R32 pairs."""

import json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from WitnessGapJoin import cube_root, representations, square, witness


def run():
    pairs = defaultdict(set)
    record = json.loads(Path("WitnessGapJoin.data.json").read_text())
    for _, _, rows in record["shards"]:
        for _, roots in rows:
            for (x, y), (z, w) in combinations(roots, 2):
                pairs[Q(z, x)].add((Q(y, x), Q(w, x)))
    checkpoint = json.loads(Path("WitnessTaxicabGraph.data.json").read_text())
    for u, nearby in checkpoint["graph"]:
        for v, w in nearby:
            if Q(u) > 1 and Q(v) > 1:
                pairs[Q(v)].add((Q(u), Q(w)))

    for b in range(2049, 65537):
        roster = representations(b)
        if len(roster) >= 3:
            break
    else:
        print(json.dumps(dict(seed=None)), flush=True)
        return

    queries, matches, controls = [], [], []
    for triple in combinations(roster, 3):
        low, high = tuple(zip(*triple))
        for i, j in combinations(range(3), 2):
            scale = low[i]
            ratio = Q(low[j], scale)
            queries.append(str(ratio))
            for x, y in sorted(pairs[ratio]):
                matches.append([str(ratio), str(x), str(y)])
                shift = (x**3 - 1) * scale**3
                third = [Q(t)**3 + shift for t in low]
                k = 3 - i - j
                forced = third[k]
                grid = square(([Q(t)**3 for t in low], [Q(t)**3 for t in high], third))
                assert third[i] == (x * scale)**3 and third[j] == (y * scale)**3
                assert len(set(map(sum, (*grid, *zip(*grid))))) == 1
                values = [t for row in grid for t in row]
                if min(values) <= 0 or len(set(values)) != 9:
                    continue
                root = cube_root(forced)
                if root is not None:
                    row = [root] * 3
                    row[i], row[j] = x * scale, y * scale
                    witness(square((low, high, row)))
                controls.append([b, triple, i, j, str(x), str(y), str(forced)])
    print(json.dumps(dict(seed=b, roster=roster, queries=queries, matches=matches,
                          controls=controls)), flush=True)


if __name__ == "__main__":
    run()
