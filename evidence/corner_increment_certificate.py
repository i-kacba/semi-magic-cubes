"""Numerical exploration for CornerIncrementCertificate.lean (not a proof).

    python3 -B corner_increment_certificate.py K PIECES

Prints the residue masks, balanced alpha cuts for the kernel pieces, and the rectangles with
greatest-entry steps alpha <= beta <= K.  Any cuts are sound (cornerCheck_append); the masks
are re-checked by `decide`, and the kernel redoes the whole scan.
"""
import sys
from math import isqrt
from sparse_gap_completion import icbrt

LIMIT = 10**7          # axial gap bound proved in SparseGapCompletion

K, PIECES = int(sys.argv[1]), int(sys.argv[2])
for q in (64, 63, 65):
    print(f"mask{q} = {sum(1 << r for r in {r * r % q for r in range(q)})}")
cost = [0] * (K + 2)
rectangles, needs_single_gap = [], []
for al in range(1, K + 1):
    for be in range(al, K + 1):
        n = 1
        while True:
            cost[al] += 1
            prod = al * be * (al + 6*n) * (be + 6*n)
            if prod < 108 * n**4:
                break
            w2 = prod - 108 * n**4
            w = isqrt(w2)
            if w * w == w2:
                base = al * be + 6*n * (al + be) + 18*n*n
                for x in (base + w, base - w):
                    if x > 0 and x % (6*n) == 0 and al + be + 6*n < x // (6*n):
                        d = x // (6*n)
                        a, b, c = d - al - be - 6*n, d - be, d - al
                        rectangles.append((a, b, c, d))
                        if b**3 - a**3 >= LIMIT and c**3 - a**3 >= LIMIT:
                            needs_single_gap.append((a, b, c, d))
                            cost[al] += icbrt(b**3 - a**3)
            n += 1
total, cuts, acc = sum(cost), [1], 0
for al in range(1, K + 1):
    acc += cost[al]
    if acc >= total * len(cuts) / PIECES and len(cuts) < PIECES:
        cuts.append(al + 1)
cuts.append(K + 1)
print(f"cuts {cuts}, scan steps {total}")
print(f"{len(rectangles)} rectangles with alpha <= beta <= {K}; "
      f"{len(needs_single_gap)} have both axial gaps >= {LIMIT} and need gapExcluded")
print("largest:", max(rectangles, key=lambda r: r[3]))
