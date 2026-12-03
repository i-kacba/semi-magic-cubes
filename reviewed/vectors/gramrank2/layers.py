#!/usr/bin/env python3
"""Enumerate the 'layer' sets A of the 3x3 array: |A ∩ π| ∈ {0,1,3} for all six
transversals π (minimum of the depth function attained at least twice on π
<=> every superlevel set meets π in 0, 1 or 3 cells)."""
from itertools import permutations, combinations

CELLS = [(i, j) for i in range(3) for j in range(3)]
TRANS = []
for p in permutations(range(3)):
    sign = 1
    for i in range(3):
        for j in range(i + 1, 3):
            if p[i] > p[j]:
                sign = -sign
    TRANS.append((frozenset((i, p[i]) for i in range(3)), sign, p))


def valid(A):
    return all(len(A & t) != 2 for t, _, _ in TRANS)


def classify(A):
    n = len(A)
    rows = {i for i, _ in A}
    cols = {j for _, j in A}
    if n == 0:
        return "empty"
    if n == 9:
        return "all"
    if len(rows) == 1 or len(cols) == 1:
        return f"axis-subset-{n}"
    for t, _, _ in TRANS:
        if A == t:
            return "transversal"
    ts = [t for t, _, _ in TRANS if t <= A]
    return f"other-{n}-with-{len(ts)}-transversals"


def main():
    out = {}
    for n in range(10):
        for c in combinations(CELLS, n):
            A = frozenset(c)
            if valid(A):
                out.setdefault(classify(A), []).append(sorted(A))
    for k in sorted(out):
        print(k, len(out[k]))
        for A in out[k][:3]:
            grid = ["".join("#" if (i, j) in A else "." for j in range(3)) for i in range(3)]
            print("    ", " ".join(grid))


if __name__ == "__main__":
    main()
