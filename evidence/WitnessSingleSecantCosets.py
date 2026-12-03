#!/usr/bin/env python3
"""Build a reflected row before joining a different adjacent-gap coset."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from pathlib import Path
from sys import argv, set_int_max_str_digits

from WitnessBandCosets import local_add, neg, orbit, red
from WitnessCubeClassJoin import cube_root, signature
from WitnessGapJoin import square
from WitnessMovingEdgeTwists import add, arm, multiple, point
from WitnessOffAxisBandJoin import additive
from WitnessOuterTwistPoints import gapkey, support
from WitnessRationalSupport import witness
from WitnessTranslatedHalfSecants import inverse, secant

ARCHIVE = Path("witness_fixed_sum.eight_cube.jsonl")


def read(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines()]


def rectangle(rows, i, j, s, t):
    a, b, d, e = (rows[i][s], rows[i][t], rows[j][s], rows[j][t])
    if None in (a, b, d, e):
        return None
    if a > b:
        a, b, d, e = b, a, e, d
    if a > d:
        a, b, d, e = d, e, a, b
    assert a**3+e**3 == b**3+d**3
    return a, b, d, e


def det(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])


def axis_residual(roots, axis, pair, neg, unknown):
    a = tuple(tuple(unknown if x is None else x for x in line) for line in roots)
    if axis:
        a = tuple(zip(*a))
    p = [(row[pair[0]], row[pair[1]]) for row in a]
    if neg is not None:
        p[neg] = inverse(p[neg])
    return det(*p)


def secant_axes(roots, corner):
    hits = set()
    for axis in (0, 1):
        for pair in combinations(range(3), 2):
            for neg in (None, 0, 1, 2):
                c = axis_residual(roots, axis, pair, neg, 0)
                m = axis_residual(roots, axis, pair, neg, 1)-c
                if (m == 0 and c == 0) or (m != 0 and (-c/m)**3 == corner):
                    hits.add((axis, pair, neg))
    return hits


@cache
def pair_key(a, b):
    return gapkey(b**3-a**3)


def independent(D, p, q, donor):
    for prime in (5,7,11,13,17,19,23,29,31,37,41,43,47):
        if D % prime == 0:
            continue
        x,y,z = (red(T,prime) for T in (p,q,donor))
        if None in (x,y,z):
            continue
        a,b = orbit(x,prime), orbit(y,prime)
        if all(local_add(z,neg(u,prime),prime) not in b for u in a):
            return dict(prime=prime,orders=[len(a),len(b)],reductions=[list(t) for t in (x,y,z)])
    return None


def assess(seed, third, pair):
    a,b,d,e = seed
    u,v = third
    z,w = pair
    corner = z**3+u**3-a**3
    roots = ((a,b,z),(d,e,w),(u,v,None))
    present = (a,b,z,d,e,w,u,v)
    if z <= b or min(*present,corner) <= 0 or len(set(present)) != 8 or corner in {r**3 for r in present}:
        return None
    vals = square(tuple(tuple(corner if r is None else r**3 for r in line) for line in roots))
    totals = {sum(r) for r in (*vals,*zip(*vals))}
    assert len(totals) == 1
    ninth = cube_root(corner)
    if ninth is not None:
        witness(square((*roots[:2],(u,v,ninth))))
    return roots,corner,totals.pop(),secant_axes(roots,corner) == {(0,(0,1),0)}


def discover():
    archive = [additive(row["square_roots"]) for row in read(ARCHIVE)]
    old = {support(tuple(tuple(Q(x) if x is not None else None for x in r) for r in g))
           for g in archive}
    r89 = read("WitnessOuterTwistPoints.scan.jsonl")
    excluded = {signature(int(f["D"])) for f in r89}
    excluded.update(signature(d) for d in (4118877, 1147627))
    donors = defaultdict(set)
    for g in archive:
        for a,b in combinations(sorted(x for r in g for x in r if x is not None), 2):
            donors[pair_key(a, b)].add((a,b))
    checked_rectangles = set()
    for record, g in enumerate(archive[40:], 41):
        for axis, rows in enumerate((g, tuple(zip(*g)))):
            for i,j in combinations(range(3),2):
                for s,t in combinations(range(3),2):
                    seed = rectangle(rows, i,j,s,t)
                    if seed is None or seed in checked_rectangles:
                        continue
                    checked_rectangles.add(seed)
                    a,b,d,e = map(Q, seed)
                    D = d**3-a**3
                    key = pair_key(seed[0], seed[2])
                    if key in excluded or len(donors[key]) < 3:
                        continue
                    third = arm((a,b),(d,e),(1,-1))
                    if third is None or third[0] <= d or len({a,b,d,e,*third}) != 6:
                        continue
                    P,Q2 = point(D,a,d),point(D,b,e)
                    for x,y in sorted(donors[key]):
                        fac = cube_root(D/(y**3-x**3))
                        if fac is None:
                            continue
                        R = (fac*x,fac*y)
                        if R in ((a,d),(b,e)):
                            continue
                        proof = independent(D,P,Q2,point(D,*R))
                        if proof is None:
                            continue
                        for word in ((0,0), (1,0),(-1,0),(0,1),(0,-1)):
                            shifted = R if word == (0,0) else secant(D,R,
                                ((a,d) if word[0] else (b,e)) if sum(word)>0 else
                                inverse((a,d) if word[0] else (b,e)))
                            if shifted is None:
                                continue
                            hit = assess((a,b,d,e),third,shifted)
                            if hit is not None and hit[3] and support(hit[0]) not in old:
                                print(json.dumps(dict(record=record,axis=axis,seed=seed,archive_donor=(x,y),
                                    third=list(map(str,third)),donor=list(map(str,R)),word=word,
                                    prime=proof,shifted=list(map(str,shifted)),corner=str(hit[1]))),flush=True)
                                return
    raise SystemExit("no qualifying frame")


def scan(frame):
    archive = [additive(row["square_roots"]) for row in read(ARCHIVE)]
    old = {support(tuple(tuple(Q(x) if x is not None else None for x in r) for r in g))
           for g in archive}
    a,b,d,e = seed = tuple(map(Q,frame["seed"]))
    third = arm((a,b),(d,e),(1,-1))
    assert third == tuple(map(Q,frame["third"]))
    D = d**3-a**3
    P,Q2,R = (point(D,*pair) for pair in ((a,d),(b,e),tuple(map(Q,frame["donor"]))))
    proof = independent(D,P,Q2,R)
    assert proof is not None and proof == frame["prime"]
    stats = Counter()
    print(json.dumps(dict(frame=frame, gap=str(D))),flush=True)
    for n in range(-3,4):
        for j in range(-3,4):
            if abs(n)+abs(j) > 3:
                continue
            stats["words"] += 1
            S = add(R,add(multiple(P,n),multiple(Q2,j)))
            if S is None or not S[0]:
                stats["pole"] += 1
                continue
            X,Y = S
            pair = ((-Y-36*D)/(6*X),(36*D-Y)/(6*X))
            assert pair[1]**3-pair[0]**3 == D
            hit = assess(seed,third,pair)
            if hit is None:
                stats["ineligible"] += 1
                continue
            roots,corner,total,single = hit
            fresh = support(roots) not in old
            stats["eligible"] += 1
            stats["single"] += single
            stats["fresh"] += fresh
            print(json.dumps(dict(word=[n,j],roots=[[None if z is None else str(z) for z in row] for row in roots],
                                  corner=str(corner),sum=str(total),single=single,fresh=fresh)),flush=True)
    print(json.dumps(dict(stats=stats)),flush=True)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    if len(argv) == 1:
        discover()
    else:
        scan(json.loads(Path(argv[1]).read_text()))
