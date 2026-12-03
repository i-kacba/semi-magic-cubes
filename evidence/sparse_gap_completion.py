"""Numerical exploration for SparseGapCompletion.lean (not a proof).

    python3 -B sparse_gap_completion.py --scan L      # which test excludes each start triple below L
    python3 -B sparse_gap_completion.py L PIECES      # Lean data for the cutoff L (cuts, triples, witnesses)

The Lean files recompute the enumeration, grouping and both tests in the kernel; the data printed
here (parameters, cuts, triple gaps, witnesses) is re-checked there and is not trusted.
"""
import sys
from collections import defaultdict
from itertools import combinations
from math import ceil, isqrt, log2


def gap(h, x):
    return h * (3*x*x + 3*x*h + h*h)          # (x + h)^3 - x^3


def icbrt(m):
    r = round(m ** (1 / 3))
    while r**3 > m:
        r -= 1
    while (r + 1)**3 <= m:
        r += 1
    return r


def pairs_of(p):
    """All (u, h), u, h > 0, with (u + h)^3 = u^3 + p, by divisor_square_iff."""
    out, h = [], 1
    while h**3 < p:
        if p % h == 0 and (4 * (p // h) - h*h) % 3 == 0:
            t = (4 * (p // h) - h*h) // 3
            s = isqrt(t)
            if s*s == t and s > h and (s - h) % 2 == 0:
                out.append(((s - h) // 2, h))
        h += 1
    return out


def representations(limit):
    steps = 1
    while steps**3 < limit:
        steps += 1                             # limit <= steps^3
    reps = defaultdict(list)
    for h in range(1, steps):
        x = 1
        while gap(h, x) < limit:
            reps[gap(h, x)].append((x, h))
            x += 1
    return steps, reps


def scan(limit):
    _, reps = representations(limit)
    triples = {d for d, v in reps.items() if len(v) >= 3}
    print(f"limit {limit}: {sum(map(len, reps.values()))} pairs, {len(triples)} gaps with three, "
          f"at most {max(map(len, reps.values()))} pairs per gap")
    for d in sorted(triples):
        for (a, ha), (b, _), (c, _) in combinations(sorted(reps[d]), 3):
            perp = [b**3 - a**3, c**3 - a**3, c**3 - b**3]
            if any(p < limit and p not in triples for p in perp):
                continue
            zs = sorted(u for u, _ in pairs_of(perp[0]))
            survivors = [u for u in zs if u not in (a, a + ha)
                         and icbrt(u**3 + perp[1])**3 == u**3 + perp[1]]
            print(f"  gap {d}, starts {(a, b, c)}: perpendicular test fails; third column z0 in {zs}, "
                  f"survivors {survivors}")


def lean_data(limit, pieces):
    steps, reps = representations(limit)
    starts = 1
    while 3*starts*starts < limit:
        starts += 1                            # limit <= 3 starts^2
    gaps = sorted(d for d, v in reps.items() for _ in v)
    n = len(gaps)
    cuts = [0] + [gaps[n * i // pieces] for i in range(1, pieces)] + [limit]
    sizes = [sum(a <= d < b for d in gaps) for a, b in zip(cuts, cuts[1:])]
    triples = {d: sorted(v)[:3] for d, v in reps.items() if len(v) >= 3}
    print(f"-- steps {steps}, starts {starts}, fuel {max(sizes)}, rounds {ceil(log2(steps - 1))}")
    print("def tripleGaps : List ℕ := [%s]\n" % ", ".join(map(str, sorted(triples))))
    print("def tripleWitnesses : List Witness := [")
    print(",\n".join("  ⟨%d, %d, %d, %d, %d, %d, %d⟩" % (d, *[v for x, h in w for v in (x, x + h)])
                     for d, w in sorted(triples.items())))
    print("]\n")
    print("def cuts : List ℕ := [%s]" % ", ".join(map(str, cuts)))


if __name__ == "__main__":
    if sys.argv[1] == "--scan":
        scan(int(sys.argv[2]))
    else:
        lean_data(int(sys.argv[1]), int(sys.argv[2]))
