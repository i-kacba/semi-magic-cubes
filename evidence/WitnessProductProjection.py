#!/usr/bin/env python3
"""Use the product projection of a marked eight-cube configuration."""

import argparse
import json
from itertools import combinations_with_replacement
from sys import set_int_max_str_digits

from WitnessFermatCycle import Q, cube_root
from WitnessRationalSupport import witness

CROSSINGS = {
    # S, a, b, c, p, d, r, e, h for [[a,b,c],[r,p,e],[?,d,h]]
    "rank_two": (549215659, 72, 678, 619, 618, 115, 178, 675, 165),
    "boyer": (241801435, 165, 619, 51, 162, 72, 115, 618, 178),
}


def on_curve(P, A, B):
    x, y = P
    return y**3 == x*(A-x)*(B-x)


def line_terms(P, direction, A, B):
    x, y = P
    u, v = direction
    L = (3*x*x-2*(A+B)*x+A*B)*u-3*y*y*v
    M = (3*x-A-B)*u*u-3*y*v*v
    N = u**3-v**3
    return L, M, N


def third(P, R, A, B):
    x, y = P
    direction = (3*y*y, 3*x*x-2*(A+B)*x+A*B) if P == R else (R[0]-x, R[1]-y)
    L, M, N = line_terms(P, direction, A, B)
    if N == 0:
        return None
    k = (-M if P == R else L) / N
    return x+k*direction[0], y+k*direction[1]


def via_infinity(P, A, B):
    L, M, _ = line_terms(P, (1, 1), A, B)
    if M == 0:
        return None
    k = -L/M
    return P[0]+k, P[1]+k


def tangent_at_infinity(A, B):
    u = (A+B)/3
    v = -u**3/(A*B-3*u*u)
    return v, v-u


def advance(points, A, B):
    out = {*points, tangent_at_infinity(A, B)}
    for P in points:
        Q0 = via_infinity(P, A, B)
        if Q0 is not None:
            out.add(Q0)
    for P, R in combinations_with_replacement(sorted(points), 2):
        Q0 = third(P, R, A, B)
        if Q0 is not None:
            out.add(Q0)
    assert all(on_curve(P, A, B) for P in out)
    return out


def complete(crossing, roots):
    S, a, b, c, p, d, *_ = crossing
    e, r, h = roots
    corner = S-r**3-a**3
    cube_values = ((a**3,b**3,c**3), (r**3,p**3,e**3), (corner,d**3,h**3))
    line_sums = [sum(s) for s in [*cube_values, *zip(*cube_values)]]
    assert line_sums == [S]*6
    eight = (a,b,c,r,p,e,d,h)
    ninth = cube_root(corner)
    distinct_eight = len(set(eight)) == 8
    if ninth is not None and ninth > 0 and len(set((*eight, ninth))) == 9:
        witness((eight[:3],eight[3:6],(ninth,*eight[6:])))
    return dict(e=str(e),r=str(r),h=str(h), corner=str(corner), ninth_is_cube=ninth is not None,
                distinct_eight=distinct_eight, all_six_sums=[str(s) for s in line_sums])


def run(name):
    crossing = tuple(map(Q, CROSSINGS[name]))
    S, a, b, c, p, d, r, e, h = crossing
    A, B = S-p**3, S-c**3
    points = {(Q(0),Q(0)), (A,Q(0)), (B,Q(0)), (e**3,e*r*h), (b**3,b*a*d)}
    assert all(on_curve(P, A, B) for P in points)
    for stage in range(1, 3):
        points = advance(points, A, B)
        positive = 0
        one_cube = 0
        scale_controls = []
        lifts = []
        for X, T in sorted(points):
            factors = (X, A-X, B-X)
            if min(factors) <= 0:
                continue
            positive += 1
            roots = tuple(cube_root(v) for v in factors)
            if None not in roots:
                assert roots[0]*roots[1]*roots[2] == T
                lifts.append(complete(crossing, roots))
            elif any(r is not None for r in roots):
                one_cube += 1
            else:
                ratio_r, ratio_h = (cube_root(v / X) for v in factors[1:])
                if ratio_r is not None and ratio_h is not None:
                    assert T == X * ratio_r * ratio_h
                    scale_controls.append((X, T, ratio_r, ratio_h))
        control = min(scale_controls, key=lambda row: sum(x.numerator.bit_length()+x.denominator.bit_length() for x in row),
                      default=None)
        print(json.dumps(dict(crossing=name, stage=stage, points=len(points),
                              positive_factors=positive, some_but_not_all_cubes=one_cube,
                              common_noncube_class=len(scale_controls),
                              common_class_control=list(map(str, control)) if control else None,
                              lifts=lifts)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("crossing", choices=CROSSINGS)
    args = parser.parse_args()
    set_int_max_str_digits(0)
    run(args.crossing)


if __name__ == "__main__":
    main()
