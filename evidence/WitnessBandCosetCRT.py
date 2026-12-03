#!/usr/bin/env python3
"""Intersect the full good-reduction periods of the R82 half-coset."""

import json
from fractions import Fraction as Q
from math import isqrt, lcm
from pathlib import Path
from sys import argv

from WitnessBandCosets import orbit, red
from WitnessDriftMordellSearch import local_add

PRIME_LIMIT = 2500
WORK_LIMIT = 150_000
CLASS_LIMIT = 1_500


class Place:
    def __init__(self, p, D, H, marks):
        self.p = p
        self.R = red(marks[2], p)
        self.A, self.B = (orbit(red(mark, p), p) for mark in marks[:2])
        self.m, self.n = len(self.A), len(self.B)
        self.cubes = {r**3 % p for r in range(p)}
        self.D, self.H = D % p, H.numerator * pow(H.denominator, -1, p) % p
        self.ok = {None: True}

    def passes(self, i, j):
        p = self.p
        S = local_add(self.R, local_add(self.A[i % self.m], self.B[j % self.n], p), p)
        if S not in self.ok:
            x, y = S
            self.ok[S] = ((-y - 36*self.D)**3 + 216*self.H*x**3) % p in self.cubes
        return self.ok[S]

    def project(self, i, j, M, N, X, Y):
        return any(self.passes(a, b) for a in range(i, X, M) for b in range(j, Y, N))

    def row_counts(self):
        return sum(self.passes(i, j) for i in range(self.m) for j in range(self.n))


def prime_places(D, H, marks):
    for p in range(7, PRIME_LIMIT, 6):
        if D % p and H.denominator % p and all(p % k for k in range(2, isqrt(p)+1)):
            yield Place(p, D, H, marks)


def full(pool):
    M, N, rows = 1, 1, [(0, 0)]
    chosen = []
    while rows:
        options = []
        for loc in pool:
            if loc.p in chosen:
                continue
            X, Y = lcm(M, loc.m), lcm(N, loc.n)
            lifts = (X//M)*(Y//N)
            if lifts*len(rows) > WORK_LIMIT:
                continue
            keep = [(a, b) for i, j in rows for a in range(i, X, M)
                    for b in range(j, Y, N) if loc.passes(a, b)]
            if len(keep) <= CLASS_LIMIT and len(keep) < lifts*len(rows):
                options.append((len(keep), lifts, loc.p, X, Y, keep))
        if not options:
            break
        _, _, p, M, N, rows = min(options)
        chosen.append(p)
        loc = next(loc for loc in pool if loc.p == p)
        print(json.dumps(dict(stage="full", p=p, orders=[loc.m, loc.n],
                              support=loc.row_counts(), period=[M, N], survivors=len(rows))), flush=True)
        used = []
        rows = projected(M, N, rows, pool, chosen, used)
        chosen.extend(used)
    return M, N, rows, chosen


def projected(M, N, rows, pool, used, decided):
    for loc in pool:
        if not rows:
            break
        if loc.p in used:
            continue
        X, Y = lcm(M, loc.m), lcm(N, loc.n)
        old = len(rows)
        rows = [(i, j) for i, j in rows if loc.project(i, j, M, N, X, Y)]
        if len(rows) < old:
            decided.append(loc.p)
            print(json.dumps(dict(stage="projection", p=loc.p, orders=[loc.m, loc.n],
                                  support=loc.row_counts(), period=[M, N], survivors=len(rows))), flush=True)
    return rows


def exact_intersection(pool, chosen):
    M, N, rows = 1, 1, [(0, 0)]
    for p in chosen:
        loc = next(loc for loc in pool if loc.p == p)
        X, Y = lcm(M, loc.m), lcm(N, loc.n)
        factors = X//M, Y//N
        rows = [(a, b) for i, j in rows for a in range(i, X, M)
                for b in range(j, Y, N) if loc.passes(a, b)]
        M, N = X, Y
        print(json.dumps(dict(stage="exact", p=p, orders=[loc.m, loc.n],
                              factors=factors, period=[M, N], survivors=len(rows))), flush=True)
    return rows


if __name__ == "__main__":
    data = json.loads(Path(argv[1]).read_text().splitlines()[0])
    D, H = int(data["gap"]), Q(data["outer_gap"])
    marks = [tuple(map(Q, xy)) for xy in data["marks"]]
    pool = list(prime_places(D, H, marks))
    print(json.dumps(dict(stage="input", prime_limit=PRIME_LIMIT, places=len(pool),
                          work_limit=WORK_LIMIT)), flush=True)
    M, N, rows, used = full(pool)
    print(json.dumps(dict(stage="final", period=[M,N], survivors=len(rows), classes=sorted(rows))), flush=True)
    exact = exact_intersection(pool, used)
    assert bool(exact) == bool(rows)
