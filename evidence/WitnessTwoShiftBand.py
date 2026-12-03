#!/usr/bin/env python3
"""Complete a saved two-shift seed throughout a band of reduced denominators."""

import json
from math import gcd
from pathlib import Path

from complete import cube_pairs, cube_root_floor, triples
from WitnessFermatCycle import Q
from WitnessGapJoin import square, witness


H, K = 10621, 6229477
FIRST, LAST, WIDTH = 2, 64, 9


def run():
    source = Path("seeds-20000.txt").read_text().splitlines()
    assert source[3].split() == [str(H), str(K)]
    marked = [tuple(cube_root_floor(v) for v in row) for row in triples(H, K)]
    assert len(marked) == 2 and len(set(marked[0] + marked[1])) == 6
    print(json.dumps(dict(gaps=[H, K], marked=marked)), flush=True)

    control_saved = False
    for lower in range(FIRST, LAST + 1, WIDTH):
        hits = []
        control = None
        all_pairs = primitive_pairs = 0
        upper = lower + WIDTH - 1
        for d in range(lower, upper + 1):
            for ax, by in cube_pairs(H * d**3):
                all_pairs += 1
                a, b = cube_root_floor(ax), cube_root_floor(by)
                if gcd(a, d) != 1:
                    continue
                assert gcd(b, d) == 1
                primitive_pairs += 1
                forced = ax + K * d**3
                x, y = Q(a, d), Q(b, d)
                cube_rows = ([Q(r)**3 for r in marked[0]], [Q(r)**3 for r in marked[1]],
                             [x**3, y**3, Q(forced, d**3)])
                m = square(cube_rows)
                assert len(set(map(sum, (*m, *zip(*m))))) == 1
                c = cube_root_floor(forced)
                if c**3 == forced:
                    hits.append([d, a, b, c])
                    r = Q(c, d)
                    if len(set(marked[0] + marked[1] + (x, y, r))) == 9:
                        witness(square((*marked, (x, y, r))))
                elif gcd(d, H) == 1 and not control_saved:
                    control = dict(d=d, a=a, b=b, forced=forced)
                    control_saved = True
        print(json.dumps(dict(lower=lower, upper=upper, all_pairs=all_pairs,
                              primitive_pairs=primitive_pairs, hits=hits,
                              control=control)), flush=True)


if __name__ == "__main__":
    run()
