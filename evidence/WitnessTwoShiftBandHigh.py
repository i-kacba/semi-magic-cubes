#!/usr/bin/env python3
"""Exhaust the three denominators around a positive secant on the saved gap."""

import json
from math import gcd

from complete import cube_pairs, cube_root_floor
from WitnessFermatCycle import Q
from WitnessGapJoin import square, witness
from WitnessTwoShiftBand import H, K
from WitnessVaryingTrades import third


def run():
    marked = ((59, 60, 186), (3, 22, 184))
    y0, x0 = third((Q(60), Q(59)), (Q(-3), Q(-22)), 1)
    assert (y0, x0) == (Q(8859, 386), Q(4387, 386))
    print(json.dumps(dict(secant=list(map(str, (y0, x0))))), flush=True)

    for d in range(x0.denominator - 1, x0.denominator + 2):
        primitive = []
        hits = []
        count = 0
        for ax, by in cube_pairs(H * d**3):
            count += 1
            a, b = cube_root_floor(ax), cube_root_floor(by)
            if gcd(a, d) != 1:
                continue
            assert gcd(b, d) == 1
            forced = ax + K * d**3
            x, y = Q(a, d), Q(b, d)
            values = square(([Q(r)**3 for r in marked[0]], [Q(r)**3 for r in marked[1]],
                             [x**3, y**3, Q(forced, d**3)]))
            assert len(set(map(sum, (*values, *zip(*values))))) == 1
            primitive.append([a, b, forced])
            c = cube_root_floor(forced)
            if c**3 == forced:
                hits.append([a, b, c])
                witness(square((*marked, (x, y, Q(c, d)))))
        print(json.dumps(dict(d=d, all_pairs=count, primitive=primitive, hits=hits)), flush=True)


if __name__ == "__main__":
    run()
