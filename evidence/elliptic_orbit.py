"""Explore rational eight-cube grids by alternating elliptic constructions."""

import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

from complete import cube_root_floor, triples
from elliptic import SOURCE_PAIRS, secant_completion, three_pair_seed
from modular_sieve import add, exact_cube_root, mordell_point


def check_grid(grid):
    base = grid[0][0] ** 3
    assert all(
        root ** 3 == row[0] ** 3 + grid[0][j] ** 3 - base
        for row in grid
        for j, root in enumerate(row)
        if root is not None
    )


def canonical(grid):
    roots = [Fraction(root) for row in grid for root in row if root is not None]
    if len(set(roots)) != 8:
        return None
    common = gcd(*(root.numerator for root in roots))
    scale = lcm(*(root.denominator for root in roots))
    integers = [int(root * scale / common) for root in roots]
    grid = (tuple(integers[:3]), tuple(integers[3:6]), (*integers[6:], None))
    forms = []
    for direction in (grid, tuple(zip(*grid))):
        for rows in ((0, 1, 2), (1, 0, 2)):
            for columns in ((0, 1, 2), (1, 0, 2)):
                values = tuple(direction[i][j] for i in rows for j in columns if (i, j) != (2, 2))
                sign = 1 if next(root for root in values if root) > 0 else -1
                forms.append(tuple(sign * root for root in values))
    key = min(forms)
    grid = (key[:3], key[3:6], (*key[6:], None))
    check_grid(grid)
    return key


def point_neighbors(first, second):
    a, b = second
    for point in (add(first, first), add(second, second), add(first, second), add(first, (a, -b))):
        if point is not None and point[0] != 0:
            x, y = point
            yield x, y
            yield x, -y


def extend(two_columns):
    for i, j in combinations(range(3), 2):
        k = 3 - i - j
        gap = two_columns[j][0] ** 3 - two_columns[i][0] ** 3
        points = [mordell_point(gap, two_columns[i][t], two_columns[j][t]) for t in range(2)]
        for a, b in point_neighbors(*points):
            x = (-b - 36 * gap) / (6 * a)
            y = (-b + 36 * gap) / (6 * a)
            assert y ** 3 - x ** 3 == gap
            candidate = ((*two_columns[i][:2], x), (*two_columns[j][:2], y), (*two_columns[k][:2], None))
            normalized = canonical(candidate)
            if normalized is not None:
                yield normalized


def neighbors(key):
    grid = (key[:3], key[3:6], (*key[6:], None))
    yield from extend(grid)
    yield from extend(tuple(zip(*grid)))


def missing_value(key):
    return key[2] ** 3 + key[6] ** 3 - key[0] ** 3


def signed_cube_root(value):
    if value == 0:
        return 0
    root = exact_cube_root(Fraction(abs(value)))
    if root is None:
        return None
    return int(root) if value > 0 else -int(root)


def source_seeds():
    for pairs in (SOURCE_PAIRS, three_pair_seed()):
        for i, j in combinations(range(3), 2):
            k = 3 - i - j
            x, y, _, _ = secant_completion(pairs, i, j)
            yield canonical(((*pairs[i], x), (*pairs[j], y), (*pairs[k], None)))
    yield canonical(((*SOURCE_PAIRS[0], 51), (*SOURCE_PAIRS[1], 162), (*SOURCE_PAIRS[2], None)))


def gap_pair_seeds(path):
    with path.open() as rows:
        for line in rows:
            small, large = map(int, line.split())
            columns = [tuple(cube_root_floor(value) for value in triple) for triple in triples(small, large)]
            for first, second in combinations(columns, 2):
                yield from extend(tuple(zip(first, second)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=3)
    parser.add_argument("--max-bits", type=int, default=256)
    parser.add_argument("--gap-pairs", type=Path)
    args = parser.parse_args()
    frontier = set(gap_pair_seeds(args.gap_pairs) if args.gap_pairs else source_seeds())
    seen = set(frontier)
    cubes = {p: {root ** 3 % p for root in range(p)} for p in (7, 9, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97)}

    for depth in range(args.depth + 1):
        survivors = signed = positive = 0
        for key in sorted(frontier):
            value = missing_value(key)
            if any(value % p not in residues for p, residues in cubes.items()):
                continue
            survivors += 1
            root = signed_cube_root(value)
            if root is None or root in key:
                continue
            signed += 1
            roots = (*key, root)
            print("SIGNED DISTINCT WITNESS", roots, flush=True)
            if all(root > 0 for root in roots):
                grid = (key[:3], key[3:6], (*key[6:], root))
                check_grid(grid)
                square = tuple(tuple(grid[(i + j) % 3][(i + 2 * j) % 3] ** 3 for j in range(3)) for i in range(3))
                assert len({sum(row) for row in (*square, *zip(*square))}) == 1
                print("POSITIVE SEMI-MAGIC SQUARE", square, flush=True)
                positive += 1
        print(f"depth={depth} grids={len(frontier)} modular_survivors={survivors} signed={signed} positive={positive}", flush=True)
        if positive or depth == args.depth:
            return
        following = set()
        over_limit = 0
        for key in sorted(frontier):
            for candidate in neighbors(key):
                if max(abs(root).bit_length() for root in candidate) > args.max_bits:
                    over_limit += 1
                elif candidate not in seen:
                    following.add(candidate)
        print(f"depth={depth} outgoing_over_height={over_limit} next={len(following)}", flush=True)
        if not following:
            return
        seen.update(following)
        frontier = following


if __name__ == "__main__":
    main()
