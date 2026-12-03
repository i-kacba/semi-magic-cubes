"""Exact necessary-condition census for signed endpoints in rational root degree six."""

from collections import Counter
from itertools import permutations, product

from degree_six import grid_maps, kernel, rectangles


def normalize_sign(values):
    opposite = tuple(-x for x in values)
    return min(values, opposite)


def endpoint_grids():
    grids = {}
    binary = [v for v in product((0, 1), repeat=3) if len(set(v)) == 2]
    for a, b in product(binary, repeat=2):
        checker = tuple(i - j for i in a for j in b)
        grids[normalize_sign(checker)] = "checker"
    # Two supported lines need opposite values in the presence of a checker.
    for levels in set(permutations((1, 0, 0))) | set(permutations((1, -1, 0))):
        for axis in (0, 1):
            values = tuple(levels[cell[axis]] for cell in product(range(3), repeat=2))
            grids[normalize_sign(values)] = "axis"
    return grids


def rational_lines(corners):
    a, b, c, d = corners
    on_line = (a == b and c == d, a == c and b == d, a == -d and b == -c)
    return {i for i in range(3) if on_line[i]}


def proportional(a, b):
    return all(x * v == y * u for x, y in zip(a, b) for u, v in zip(a, b))


def obstruction(start, end, types):
    for rectangle in rectangles:
        colours = {types[i] for i in rectangle}
        if len(colours) != 1:
            continue
        if colours != {0}:
            return "degree-one pencil"
        a = tuple(start[i] for i in rectangle)
        c = tuple(end[i] for i in rectangle)
        if proportional(a, c) or not (rational_lines(a) & rational_lines(c)):
            return "quadratic rectangle"
    middle_monomials = sum(types[i] == start[i] == end[i] == 0 for i in range(9))
    if middle_monomials > 1:
        return "proportional middle monomials"

    equations = []
    anchored = [rect for rect in rectangles if rect[0] == 0]
    for endpoint, first_order_type in ((start, 1), (end, 2)):
        factors = [3 * endpoint[i]**2 if types[i] == 0 else int(types[i] == first_order_type)
                   for i in range(9)]
        for rectangle in anchored:
            row = [0] * 9
            for i, sign in zip(rectangle, (1, -1, -1, 1)):
                row[i] = sign * factors[i]
            equations.append(row)
    basis = kernel(equations)
    coeff = [tuple(v[i] for v in basis) for i in range(9)]
    for i in range(9):
        for j in range(i):
            if types[i] != types[j]:
                continue
            if types[i] == 0:
                u = (start[i], end[i]) + coeff[i]
                v = (start[j], end[j]) + coeff[j]
                if proportional(u, v):
                    return "proportional quadratic roots"
            elif not any(coeff[i] + coeff[j]):
                return "proportional endpoint monomials"

    for endpoint, first_order_type in ((start, 1), (end, 2)):
        def lower_order_at_zero(i):
            if types[i] == 0:
                return 3
            if types[i] == first_order_type:
                return 1 if any(coeff[i]) else 4
            return 2

        for a, b, c, d in rectangles:
            for i, j, k, l in ((a, b, c, d), (c, d, a, b), (a, c, b, d), (b, d, a, c)):
                if endpoint[i] != 0 or endpoint[j] != 0:
                    continue
                if min(lower_order_at_zero(i), lower_order_at_zero(j)) < 3:
                    continue
                if endpoint[k] == endpoint[l] != 0:
                    return "equal nonzero quadratic jets"
                if types[k] == types[l] == first_order_type:
                    return "equal linear jets or proportional monomials"
    return "survives"


def run():
    grids = endpoint_grids()
    seen = set()
    counts = Counter()
    number_of_pairs = 0
    for start, end in product(grids, repeat=2):
        if (start, end) in seen or grids[start] == grids[end] == "axis":
            continue
        number_of_pairs += 1
        for g in grid_maps:
            a = normalize_sign(tuple(start[i] for i in g))
            c = normalize_sign(tuple(end[i] for i in g))
            seen.update(((a, c), (c, a)))
        zero = [i for i in range(9) if start[i] == end[i] == 0]
        for labels in product(range(3), repeat=len(zero)):
            if not any(labels):
                continue
            types = [0] * 9
            for i, colour in zip(zero, labels):
                types[i] = colour
            counts[obstruction(start, end, types)] += 1
    print("endpoint pairs up to symmetry:", number_of_pairs)
    print("assignments:", sum(counts.values()))
    for reason, count in sorted(counts.items()):
        print(reason, count)
    assert counts["survives"] == 0


if __name__ == "__main__":
    run()

