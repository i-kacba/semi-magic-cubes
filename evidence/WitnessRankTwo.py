#!/usr/bin/env python3
"""Intersect two rational Mordell–Weil boxes at fixed cube sum 549215659."""

import argparse
import json
from itertools import product
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessFermatCycle import Q, add, cube_root, multiples, point, root_pair
from WitnessRationalSupport import witness

S = Q(549215659)
SECTIONS = {618: ((178, 675), (115, 678)), 619: ((72, 678), (165, 675))}


def positive_coordinates(anchor, bound, keys=None):
    total = S - anchor**3
    bases = [point(Q(u), Q(v)) for u, v in SECTIONS[anchor]]
    powers = [multiples(P, bound) for P in bases]
    coords = {}
    for (m, U), (n, V) in product(*[sorted(p.items()) for p in powers]):
        pair = root_pair(total, add(U, V))
        if pair is None or min(pair) <= 0:
            continue
        x, y = pair
        if keys is not None and abs(m) <= 12 and abs(n) <= 12:
            if anchor != 618 or x not in (675, 678):
                mod = 1000003
                keys[m+12].append((abs(x.numerator) % mod)*mod + x.denominator % mod)
        if x in coords:
            assert coords[x][0] == y
        coords.setdefault(x, (y, (m, n)))
    return coords


def complete(e, left, right):
    r, h = left[0], right[0]
    roots = (Q(72), Q(678), Q(619), r, Q(618), e, Q(115), h)
    if len(set(roots)) != 8:
        return "repeated root"
    corner = S - r**3 - 72**3
    assert corner == S - 115**3 - h**3
    if corner <= 0 or corner in {x**3 for x in roots}:
        return "nonpositive or repeated ninth value"
    value = cube_root(corner)
    if value is not None:
        witness((roots[:3], roots[3:6], (value, *roots[6:])))
    return dict(roots=list(map(str, roots)), corner=str(corner))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument("--certificate", type=Path, help="write the signature rows for the radius-12 box")
    args = parser.parse_args()
    set_int_max_str_digits(0)
    if args.bound < 1:
        parser.error("bound must be at least one")
    if args.certificate and args.bound < 12:
        parser.error("--certificate requires a bound of at least 12")
    keys = [[[] for _ in range(25)] for _ in SECTIONS] if args.certificate else [None, None]
    left = positive_coordinates(618, args.bound, keys[0])
    print(json.dumps(dict(anchor=618, bound=args.bound, positive=len(left))), flush=True)
    right = positive_coordinates(619, args.bound, keys[1])
    print(json.dumps(dict(anchor=619, bound=args.bound, positive=len(right))), flush=True)
    for value in sorted(left.keys() & right.keys()):
        print(json.dumps(dict(shared=str(value), coeffs=[left[value][1], right[value][1]],
                              result=complete(value, left[value], right[value]))), flush=True)
    if args.certificate:
        args.certificate.write_text(json.dumps(keys) + "\n")


if __name__ == "__main__":
    main()
