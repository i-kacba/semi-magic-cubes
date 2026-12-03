"""Exact connected-case scan for rational cubic coefficient directions."""

from functools import lru_cache
from itertools import combinations, permutations
from math import gcd, isqrt
from pathlib import Path
import re
import sys

MIXED = {
    (0, 1, 0, 0): 2, (1, 1, 0, 0): 3,
    (0, 0, 1, 0): 4, (0, 0, 1, 1): 12,
    (1, 2, 1, 0): 7, (0, 1, 2, 1): 14,
    (0, 1, 1, 0): 6,
}
DIFF_PAIRS = {frozenset(pair) for pair in ((2, 7), (4, 14))}
SUM_PAIRS = {frozenset(pair) for pair in
             ((2, 12), (2, 14), (3, 4), (3, 12), (3, 14), (4, 7), (7, 12), (7, 14))}
BOXES = tuple((3*i+j, 3*i+l, 3*k+j, 3*k+l)
              for i, k in combinations(range(3), 2)
              for j, l in combinations(range(3), 2))
SYMMETRIES = tuple(tuple(3*rows[i]+cols[j] if not tr else 3*cols[j]+rows[i]
                         for i in range(3) for j in range(3))
                   for tr in (False, True) for rows in permutations(range(3))
                   for cols in permutations(range(3)))


def cube(a, b):
    return (a**3, 3*a*a*b, 3*a*b*b, b**3)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def det(u, v, w):
    return (u[0]*(v[1]*w[2]-v[2]*w[1]) -
            u[1]*(v[0]*w[2]-v[2]*w[0]) +
            u[2]*(v[0]*w[1]-v[1]*w[0]))


def cross(u, v, w):
    return tuple((-1)**i * det(u[:i]+u[i+1:], v[:i]+v[i+1:], w[:i]+w[i+1:])
                 for i in range(4))


@lru_cache(None)
def divisors(n):
    return tuple(sorted({j for i in range(1, isqrt(n)+1) if n % i == 0
                         for j in (i, n//i)}))


@lru_cache(None)
def menu(rays):
    """Finite rational pure rays in the linear span of up to three rays."""
    basis = list(dict.fromkeys(rays))
    if len(basis) == 3 and not any(cross(*basis)):
        basis.pop()
    initial = len(basis)
    for e in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)):
        if len(basis) == 1 and not any(basis[0][i]*e[j] != basis[0][j]*e[i]
                                       for i, j in combinations(range(4), 2)):
            continue
        if len(basis) == 2 and not any(cross(*basis, e)):
            continue
        if len(basis) < 3:
            basis.append(e)
    n = cross(*basis)
    assert any(n)
    coeff = (n[0], 3*n[1], 3*n[2], n[3])
    d = gcd(*coeff)
    coeff = tuple(c//d for c in coeff)
    slopes = []
    if coeff[-1] == 0:
        slopes.append((0, 1))
    while coeff[-1] == 0:
        coeff = coeff[:-1]
    if coeff[0] == 0:
        slopes.append((1, 0))
    while coeff[0] == 0:
        coeff = coeff[1:]
    if len(coeff) > 1:
        for a in divisors(abs(coeff[-1])):
            for b0 in divisors(abs(coeff[0])):
                if gcd(a, b0) != 1:
                    continue
                for b in (-b0, b0):
                    if sum(c*b**i*a**(len(coeff)-1-i) for i, c in enumerate(coeff)) == 0:
                        slopes.append((a, b))
    out = []
    for a, b in slopes:
        p = cube(a, b)
        if initial == 1 and p != basis[0]:
            continue
        if initial == 2 and any(cross(*basis[:2], p)):
            continue
        out.append(p)
    return tuple(out)


def local_mixed(path):
    table = re.search(r'def localPatterns : List ℕ := \[([^\]]+)\]', path.read_text()).group(1)
    return frozenset(map(int, re.findall(r'\d+', table)))


def local_table(accepted):
    @lru_cache(None)
    def valid(rays):
        if all(p in MIXED for p in rays):
            return sum(MIXED[p] << (4*i) for i, p in enumerate(rays)) in accepted
        vectors = [cross(*triple) for triple in combinations(rays, 3)]
        if not any(map(any, vectors)):
            return True
        return all(map(any, vectors)) and dot(vectors[0], rays[3]) == 0
    return valid


def connected(mixed):
    edges = set(mixed)
    while True:
        new = set(edges)
        for box in BOXES:
            if sum(i in edges for i in box) == 3:
                new.update(box)
        if len(new) == 9:
            return True
        if new == edges:
            return False
        edges = new


def masks(want_connected):
    for bits in range(512):
        mixed = {i for i in range(9) if bits >> i & 1}
        if len(mixed) == 9 or not mixed or connected(mixed) != want_connected:
            continue
        if any(mixed.isdisjoint(box) for box in BOXES):
            continue
        if any(sum(1 << j for j, i in enumerate(p) if i in mixed) < bits
               for p in SYMMETRIES):
            continue
        yield mixed


def has_basepoint(rays):
    return any(all(not dot(p, (s**3, s*s*t, s*t*t, t**3)) for p in rays)
               for s, t in ((0, 1), (1, 0), (-1, 1)))


def run(path):
    local = local_table(local_mixed(path))
    masks_seen = 0
    for m in masks(want_connected=True):
        masks_seen += 1
        profile = [None]*9
        counts = [0, 0]
        by_cell = [[box for box in BOXES if i in box] for i in range(9)]
        # Close as many mixed rectangles as possible during the assignment.
        order = []
        remaining = set(m)
        while remaining:
            i = max(remaining, key=lambda i: sum(len(set(box) & set(order))**3
                                                for box in by_cell[i] if set(box) <= m))
            remaining.remove(i)
            order.append(i)

        def good(i):
            for box in by_cell[i]:
                known_mixed = [j for j, k in enumerate(box) if k in m and profile[k] is not None]
                if len(set(box) & m) == len(known_mixed) == 2:
                    j, k = known_mixed
                    pair = frozenset(MIXED[profile[box[l]]] for l in (j, k))
                    if pair not in (SUM_PAIRS if j+k == 3 else DIFF_PAIRS):
                        return False
                if all(profile[k] is not None for k in box) and not local(
                        tuple(profile[k] for k in box)):
                    return False
            return True

        def fill_pure():
            choices = []
            for box in BOXES:
                missing = [i for i in box if profile[i] is None]
                if len(missing) == 1:
                    choices.append((len(opts := menu(tuple(sorted(
                        profile[i] for i in box if profile[i] is not None)))), missing[0], opts))
            if not choices:
                assert all(p is not None for p in profile)
                counts[1] += 1
                print('Full coefficient directions:', tuple(profile), flush=True)
                return None if has_basepoint(profile) else tuple(profile)
            _, i, opts = min(choices)
            for p in opts:
                profile[i] = p
                if good(i) and (answer := fill_pure()) is not None:
                    return answer
            profile[i] = None
            return None

        def fill_mixed(k):
            if k == len(order):
                counts[0] += 1
                return fill_pure()
            i = order[k]
            for p in MIXED:
                profile[i] = p
                if good(i) and (answer := fill_mixed(k+1)) is not None:
                    return answer
            profile[i] = None
            return None

        witness = fill_mixed(0)
        print(sorted(m), counts, 'witness' if witness is not None else 'empty', flush=True)
        if witness is not None:
            print(witness, flush=True)
            raise SystemExit(1)
    print('Connected rational masks:', masks_seen, flush=True)
    print('Disconnected mixed masks:', [sorted(m) for m in masks(want_connected=False)], flush=True)


if __name__ == '__main__':
    run(Path(sys.argv[1]))
