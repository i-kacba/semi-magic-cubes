"""Enumerate character contributions on the double plane of a generic grid plane."""

from collections import Counter
from itertools import combinations, permutations, product

CELLS = tuple(product(range(3), repeat=2))
SAME = tuple((k, l) for k, l in combinations(range(9), 2)
             if any(a == b for a, b in zip(CELLS[k], CELLS[l])))
DISJOINT = tuple(pair for pair in combinations(range(9), 2) if pair not in SAME)
TRANSVERSALS = tuple(tuple(3 * i + j for i, j in enumerate(p))
                     for p in permutations(range(3)))


def representative(coefficients):
    a0, a1, a2, b0, b1, b2 = coefficients
    return ((a0-a2) % 3, (a1-a2) % 3, 0,
            (b0+a2) % 3, (b1+a2) % 3, (b2+a2) % 3)

def main():
    cell_weights = [v + ((-sum(v)) % 3,) for v in product(range(3), repeat=8)]
    chars = [(a, b, 0, c, d, (-a-b-c-d) % 3) for a, b, c, d in product(range(3), repeat=4)]
    assert len(chars) == 81
    line_chars = set()
    for tr in TRANSVERSALS:
        i, j = CELLS[tr[0]]
        h, k = CELLS[tr[1]]
        for sign in (1, -1):
            v = [0] * 6
            v[i] += sign
            v[j + 3] -= sign
            v[h] -= sign
            v[k + 3] += sign
            line_chars.add(representative(v))
    assert len(line_chars) == 12 and line_chars < set(chars)
    totals = Counter()
    for v in sorted(chars):
        delta = [v[i] + v[3+j] for i, j in CELLS]
        contributions = []
        for minus in cell_weights:
            plus = tuple((s + d) % 3 for s, d in zip(minus, delta))
            square = sum(-a*a - b*b + 4*a*b for a, b in zip(plus, minus))
            square += 2 * sum(plus[i]*plus[j] + minus[i]*minus[j] for i, j in SAME)
            square += 2 * sum(plus[i]*minus[j] + minus[i]*plus[j] for i, j in DISJOINT)
            assert square >= 0 and square % 9 == 0, (v, minus, square)
            degree = sum(plus) + sum(minus)
            assert degree % 3 == 0
            if square == 0 and degree:
                assert degree % 6 == 0
                if degree > 6:
                    contributions.append(degree // 6 - 1)
        status = "line" if v in line_chars else "other ordered" if sum(v[:3]) % 3 == 0 else "other cell"
        assert contributions == ([1] if status == "line" else []), (v, contributions)
        totals[status, tuple(sorted(contributions))] += 1
        if contributions:
            print(v, status, contributions)
    print("Histogram ((type, nonzero contributions), frequency):")
    for item in sorted(totals.items()):
        print(item)
    print("Irregularity:", sum(sum(parts)*count for (_, parts), count in totals.items()))

if __name__ == "__main__":
    main()
