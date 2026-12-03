#!/usr/bin/env python3
"""Join two row-difference curves at the cube in the middle row."""

import json

from complete import cube_pairs, cube_root_floor
from WitnessFermatCycle import Q
from WitnessGapJoin import square, witness


BASE = 386
FIRST = (3 * BASE, 4387, 59 * BASE)
SECOND = (22 * BASE, 8859, 60 * BASE)
D0 = FIRST[1]**3 - FIRST[0]**3
D1 = FIRST[2]**3 - FIRST[1]**3


def run():
    assert len(set(FIRST + SECOND)) == 6 and all(r > 0 for r in FIRST + SECOND)
    assert len({b**3 - a**3 for a, b in zip(FIRST, SECOND)}) == 1
    print(json.dumps(dict(base=BASE, first=FIRST, second=SECOND, gaps=[D0, D1])), flush=True)

    for m in range(1, 5):
        fixed = tuple(r * m for r in FIRST + SECOND)
        pairs = []
        hits = []
        control = None
        for u, v in cube_pairs(D0 * m**3):
            a, b = cube_root_floor(u), cube_root_floor(v)
            pairs.append([a, b])
            forced = v + D1 * m**3
            c = cube_root_floor(forced)
            values = tuple((p**3, q**3, r)
                           for p, q, r in zip(fixed[:3], fixed[3:], (u, v, forced)))
            semimagic = square(values)
            assert len(set(map(sum, (*semimagic, *zip(*semimagic))))) == 1
            if c**3 == forced:
                hits.append([a, b, c])
                if len(set(fixed + (a, b, c))) == 9:
                    grid = tuple(tuple(Q(x) for x in line)
                                 for line in zip(fixed[:3], fixed[3:], (a, b, c)))
                    witness(square(grid))
            elif m == 1 and len(set(fixed + (a, b))) == 8 and control is None:
                control = dict(a=a, b=b, forced=forced)
        print(json.dumps(dict(multiplier=m, pairs=pairs, joined=hits, control=control)), flush=True)


if __name__ == "__main__":
    run()
