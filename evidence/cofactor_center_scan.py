#!/usr/bin/env python3
"""Screen saved eight-cube tables for distinct modulo-prime phase centers."""

import itertools
import json
import math
import sys
from fractions import Fraction


cells = tuple(itertools.product(range(3), repeat=2))
permutations = tuple(itertools.permutations(range(3)))


def cube_root(v):
    def exact(n):
        hi = 1 << ((n.bit_length() + 2) // 3)
        lo = 0
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid**3 <= n:
                lo = mid
            else:
                hi = mid
        return next((x for x in (lo, hi) if x**3 == n), None)

    if v <= 0:
        return None
    a, b = exact(v.numerator), exact(v.denominator)
    return Fraction(a, b) if a is not None and b is not None else None


def arrays(record):
    if isinstance(record, dict):
        for key, value in record.items():
            if key in {"square_roots", "roots", "grid", "eight_roots"}:
                if isinstance(value, list) and len(value) == 3 and all(
                    isinstance(row, list) and len(row) == 3 for row in value
                ):
                    try:
                        yield key, tuple(
                            None if x is None else Fraction(x) for row in value for x in row
                        )
                    except (ValueError, TypeError, ZeroDivisionError):
                        pass
            yield from arrays(value)
    elif isinstance(record, list):
        for value in record:
            yield from arrays(value)


def cube_table(roots):
    if roots.count(None) != 1 or any(x is not None and x <= 0 for x in roots):
        return None
    scale = math.lcm(*(x.denominator for x in roots if x is not None))
    integers = [None if x is None else int(x * scale) for x in roots]
    divisor = math.gcd(*(x for x in integers if x is not None))
    roots = tuple(None if x is None else x // divisor for x in integers)
    i, j = cells[roots.index(None)]
    r, c = (i + 1) % 3, (j + 1) % 3
    cubes = [None if x is None else x**3 for x in roots]
    cubes[3 * i + j] = cubes[3 * r + j] + cubes[3 * i + c] - cubes[3 * r + c]
    if min(cubes) <= 0 or len(set(cubes)) != 9:
        return None
    if not all(cubes[3 * a + b] + cubes[0] == cubes[3 * a] + cubes[b] for a, b in cells):
        return None
    return roots, tuple(cubes)


def phase_centers(roots, p, w):
    centers = set()
    for r, c in itertools.product(permutations, repeat=2):
        base = next(roots[3 * r[0] + j] for j in c if roots[3 * r[0] + j] is not None)
        if base % p == 0:
            continue
        if all(
            roots[3 * r[i] + c[j]] is None
            or (roots[3 * r[i] + c[j]] - base * pow(w, i * j, p)) % p == 0
            for i, j in cells
        ):
            centers.add((r[0], c[0]))
    return centers


def main(path, limit):
    primes = [
        p for p in range(7, limit + 1, 6)
        if all(p % d for d in range(2, math.isqrt(p) + 1))
    ]
    roots_of_unity = {p: next(w for w in range(2, p) if (w * w + w + 1) % p == 0) for p in primes}
    seen = set()
    single = simultaneous = 0
    with open(path, encoding="utf-8") as data:
        for line in data:
            for key, arr in arrays(json.loads(line)):
                alternatives = [arr]
                if key == "grid":
                    alternatives.append(tuple(None if x is None else cube_root(x) for x in arr))
                for roots in alternatives:
                    for orientation in (roots, tuple(roots[3 * ((i+j) % 3) + ((i-j) % 3)] for i,j in cells)):
                        table = cube_table(orientation)
                        if table is None:
                            continue
                        roots, cubes = table
                        signature = (roots, cubes)
                        if signature in seen:
                            continue
                        seen.add(signature)
                        gap = math.gcd(*(v - cubes[0] for v in cubes[1:]))
                        marks = [(p, phase_centers(roots, p, roots_of_unity[p])) for p in primes if gap % p == 0]
                        marks = [(p, marks_at_p) for p, marks_at_p in marks if marks_at_p]
                        single += bool(marks)
                        if any(len(a | b) > 1 for (_, a), (_, b) in itertools.combinations(marks, 2)):
                            simultaneous += 1
                            print("witness", roots, cubes, marks, flush=True)
    print("eight_tables", len(seen), "prime_limit", limit, "phase_tables", single, "two_centers", simultaneous)


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]))
