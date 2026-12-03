#!/usr/bin/env python3
"""Rematch the two complete rows or columns of every aligned marked cycle."""

import json
from itertools import chain, permutations
from pathlib import Path

from WitnessCommonSumJoin import marked_grid
from WitnessFermatCycle import Q
from WitnessRationalSupport import full_lines, witness
from witness_fixed_sum_cert import pari


def exact_root(x):
    a = int(pari.sqrtnint(x,3))
    return a if a**3 == x else None


def run():
    groups = json.loads(Path("WitnessCommonSumJoin.input.json").read_text())
    kept = []
    counts = dict(tested=0, positive=0, three_cubes=0, nonrepeating_three=0, nonrepeating_two=0,
                  independent_eight=0)
    for d, entries in groups:
        aligned = {tuple(sorted(full_lines(marked_grid(tuple(Q(x,k) for x in roots)))))
                   for _,_,k,roots in entries}
        assert len(aligned) == 1
        # A copy with another scale or a marked symmetry has exactly the same rematches.
        source,S,k,roots = entries[0]
        grid = marked_grid(roots)
        for side, (top, bottom) in enumerate((grid[1:], tuple(zip(*grid))[1:])):
            for idx, second in enumerate(permutations(bottom)):
                counts["tested"] += 1
                vals = tuple(S-x**3-y**3 for x,y in zip(top,second))
                if min(vals) <= 0:
                    continue
                counts["positive"] += 1
                last = tuple(exact_root(v) for v in vals)
                have = tuple(x for x in last if x is not None)
                counts["three_cubes"] += len(have)==3
                if len(set((*top,*second,*have))) != 6+len(have):
                    continue
                if len(have) == 3:
                    counts["nonrepeating_three"] += 1
                    witness(tuple(tuple(map(Q,row)) for row in (top,second,last)))
                if len(have) != 2:
                    continue
                counts["nonrepeating_two"] += 1
                # Put the missing cell at the upper left before taking the line key.
                col = last.index(None)
                cc = (col,*[j for j in range(3) if j != col])
                moved = ((last[col],last[cc[1]],last[cc[2]]),tuple(top[j] for j in cc),tuple(second[j] for j in cc))
                key = tuple(sorted(full_lines(tuple(tuple(None if a is None else Q(a,k) for a in row)
                                                    for row in moved))))
                if key in aligned:
                    continue
                counts["independent_eight"] += 1
                kept.append(dict(source=source,sum=S,cube_class=d,scale=k,side=side,perm=idx,
                                 roots=moved,corner=vals[col]))
    print(json.dumps(dict(**counts, controls=kept)),flush=True)


if __name__ == "__main__":
    run()
