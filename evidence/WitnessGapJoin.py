#!/usr/bin/env python3
"""Join two complete translated rows with two entries of a third row."""

import json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path

from WitnessFermatCycle import cube_root, pari
from WitnessRationalSupport import witness


LIMIT = 2048
SHARD = 32


def representations(b):
    gap = 3 * b * (b + 1) + 1
    pairs = []
    for d in range(1, int(pari.sqrtnint(gap, 3)) + 1, 6):
        if gap % d:
            continue
        x = (isqrt((4 * (gap // d) - d * d) // 3) - d) // 2
        if x > 0 and (x + d)**3 - x**3 == gap:
            pairs.append((x, x + d))
    return sorted(pairs)


def square(grid):
    return tuple(tuple(grid[(1-i-j) % 3][(i-j+2) % 3] for j in range(3)) for i in range(3))


def run():
    rows = []
    secondary = defaultdict(set)
    stats = []
    for start in range(1, LIMIT + 1, SHARD):
        counts = [0, 0, 0, 0]
        roster = []
        for b in range(start, start + SHARD):
            if b == 618:
                continue
            pairs = representations(b)
            assert (b, b + 1) in pairs
            counts[0] += 1
            counts[1] += len(pairs)
            if len(pairs) > 1:
                roster.append([b, pairs])
                counts[2] += 1
                for (x, y), (z, w) in combinations(pairs, 2):
                    secondary[Q(z, x)].add((Q(y, x), Q(w, x)))
            if len(pairs) > 2:
                counts[3] += 1
                rows.extend((b, triple) for triple in combinations(pairs, 3))
        stats.append([start, counts, roster])

    checkpoint = json.loads(Path("WitnessTaxicabGraph.data.json").read_text())
    old = defaultdict(set)
    for u, nearby in checkpoint["graph"]:
        top = Q(u)
        if top > 1:
            for v, w in nearby:
                lower, upper = Q(v), Q(w)
                if lower > 1:
                    old[lower].add((top, upper))

    queries, matches, controls = [], [], []
    for b, triple in rows:
        lowers, uppers = tuple(zip(*triple))
        for i, j in combinations(range(3), 2):
            k = 3 - i - j
            scale = lowers[i]
            key = Q(lowers[j], scale)
            hits = secondary[key] | old[key]
            queries.append([b, triple, i, j, str(key), len(secondary[key]), len(old[key])])
            for first, second in sorted(hits):
                matches.append([b, i, j, str(first), str(second)])
                gap = (first**3 - 1) * scale**3
                nine = [Q(x)**3 for x in lowers + uppers] + [Q(x)**3 + gap for x in lowers]
                assert nine[6+i] == (first * scale)**3 and nine[6+j] == (second * scale)**3
                sums = square((nine[:3], nine[3:6], nine[6:]))
                assert len(set(map(sum, (*sums, *zip(*sums))))) == 1
                if min(nine) <= 0 or len(set(nine)) != 9:
                    continue
                forced = nine[6+k]
                root = cube_root(forced)
                if root is not None:
                    bottom = [root] * 3
                    bottom[i], bottom[j] = first * scale, second * scale
                    witness(square((lowers, uppers, bottom)))
                controls.append([b, triple, i, j, str(first), str(second), str(forced)])

    result = dict(shards=stats, queries=queries, matches=matches, controls=controls)
    Path("WitnessGapJoin.data.json").write_text(json.dumps(result) + "\n")
    print(json.dumps(dict(bounds=[1, LIMIT], skipped=[618],
                          counts=[sum(row[1][idx] for row in stats) for idx in range(4)],
                          triples=len(rows), queries=len(queries), matches=len(matches),
                          controls=len(controls))), flush=True)


if __name__ == "__main__":
    run()
