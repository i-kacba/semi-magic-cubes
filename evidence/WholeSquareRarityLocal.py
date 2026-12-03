"""Small exact residue counts and block recursions for the two local models."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product


def cube_multiplicities(q):
    return Counter(pow(x, 3, q) for x in range(q))


def direct_counts(p, k):
    """Two independent row-moment sums, minus their nonprimitive parts."""
    q = p**k
    weights = cube_multiplicities(q)

    def totals(w):
        roots = projected = 0
        for d, e in product(range(q), repeat=2):
            all_roots = start_root = 0
            for x, weight in w.items():
                a = w.get((x + d) % q, 0)
                b = w.get((x + e) % q, 0)
                all_roots += weight * a * b
                if a and b:
                    start_root += weight
            roots += all_roots**3
            projected += all_roots * start_root**2
        return roots, projected

    return tuple(
        full - zero
        for full, zero in zip(
            totals(weights), totals({v: n for v, n in weights.items() if v % p == 0})
        )
    )


@cache
def residue_patterns(p, a, b, marked, base):
    """Sum branches with the same zero blocks and the same number of marked zeros."""
    q = p**base
    cubes = cube_multiplicities(q)
    patterns = Counter()
    for starts in product(cubes, repeat=a + b - 1):
        u, v = starts[:a], starts[a:]
        v = (0,) + tuple((x - u[0]) % q for x in v)
        if any((x + y) % q not in cubes for x in u for y in v):
            continue
        blocks = []
        for label in sorted({x % p for x in u} & {(-y) % p for y in v}):
            rows = {i: k for k, i in enumerate(i for i, x in enumerate(u) if x % p == label)}
            cols = {j: k for k, j in enumerate(j for j, y in enumerate(v) if (-y) % p == label)}
            submarks = tuple((rows[i], cols[j]) for i, j in marked if i in rows and j in cols)
            blocks.append((len(rows), len(cols), submarks))
        patterns[tuple(blocks)] += 1
    return patterns


@cache
def factor(p, a, b, marked, k, primitive=False):
    """Normalized finite root count. k=None computes the convergent marked-forest limit."""
    if k == 0:
        return Fraction(1)
    base = 2 if p == 3 and k != 1 else 1
    unit_weight = cube_multiplicities(p**base)[1]
    d = a + b - 1
    depth = min(k, 3) if k is not None else 3
    total = Fraction(0)
    self_coefficient = Fraction(0)
    for blocks, count in residue_patterns(p, a, b, marked, base).items():
        full_zero = len(blocks) == 1 and blocks[0][:2] == (a, b)
        if primitive and full_zero:
            continue
        t = sum(i + j - 1 for i, j, _ in blocks)
        s = sum(len(marks) for _, _, marks in blocks)
        exponent = (depth - 1) * s - (depth - base) * t - base * d
        term = count * Fraction(p)**exponent * unit_weight**(len(marked) - s)
        if k is None and full_zero:
            self_coefficient = term
            continue
        if depth == 3:
            for i, j, marks in blocks:
                term *= factor(p, i, j, marks, None if k is None else k - 3)
        total += term
    if self_coefficient >= 1:
        raise ValueError("the given marking does not have a convergent recursion")
    return total / (1 - self_coefficient)


def main():
    all_cells = tuple(product(range(3), repeat=2))
    seeds = tuple(ij for ij in all_cells if 0 in ij)
    rectangle_seeds = ((0, 0), (0, 1), (1, 0))

    for p, k in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (7, 1)):
        roots, projected = direct_counts(p, k)
        q = p**k
        assert Fraction(roots, q**5) == factor(p, 3, 3, all_cells, k, True)
        assert Fraction(projected, q**5) == factor(p, 3, 3, seeds, k, True)
        print(f"p={p} k={k}: {roots=}, {projected=}")

    for p in (2, 3, 7):
        joint = factor(p, 3, 3, seeds, None, True) / (1 - Fraction(1, p**5))
        marginal = factor(p, 2, 2, rectangle_seeds, None)
        print(f"p={p}: {joint=}, {marginal=}, marginal^4={marginal**4}")


if __name__ == "__main__":
    main()
