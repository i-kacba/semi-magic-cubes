#!/usr/bin/env python3
"""Test the six Fermat gaps for k=3t and k³/3 dividing a signed root difference."""

import json
from math import isqrt

from WitnessFermatPrimePower import EDGES, edge_data, finish, lean_divs, pari


def search(edge):
    gap, factors, _ = edge_data(edge)
    cap = int(pari.sqrtnint(4 * gap // 27, 3))
    trials = 0
    hits = []
    for s in lean_divs(factors):
        q = gap // s
        if q % 3 != 1:
            continue
        for t in range(1, isqrt(cap // s) + 1):
            trials += 1
            a = 9 * t**3 * s
            disc = 4 * q - (a * a) // 3
            assert disc >= 0
            r = isqrt(disc)
            if r * r != disc:
                continue
            for w in sorted({r, -r}):
                if (w - a) % 2:
                    continue
                y = (w - a) // 2
                x = y + a
                if x == 0 or y == 0 or (x > 0) != (edge[0] < 2) or (y > 0) != (edge[1] < 2):
                    continue
                k = 3 * t
                assert x**3 - y**3 == k**3 * gap and x % 3 != 0
                hits.append(dict(k=k, s=s, X=x, Y=y, status=finish(k, edge, x, y)))
    print(json.dumps(dict(edge=edge, gap=gap, cap=cap, trials=trials, solutions=hits)), flush=True)


if __name__ == "__main__":
    for edge in EDGES:
        search(edge)
