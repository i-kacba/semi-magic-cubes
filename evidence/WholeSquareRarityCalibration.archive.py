"""Read the eight recorded roots of the fixed-sum and Euler samples."""

from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import json
import sys


def hole_key(roots):
    denominator = lcm(*(r.denominator for r in roots))
    integers = [int(denominator * r) for r in roots]
    scale = gcd(*integers)
    matrix = [r // scale for r in integers] + [0]
    orders = [(0, 1, 2), (1, 0, 2)]
    keys = []
    for rows in orders:
        for cols in orders:
            keys.append(tuple(matrix[3 * i + j] for i in rows for j in cols))
            keys.append(tuple(matrix[3 * j + i] for i in rows for j in cols))
    return min(keys)


def records(path):
    with path.open() as stream:
        for line in stream:
            if line.strip():
                yield json.loads(line)


def fixed_sum(path):
    counts, core_counts, keys = Counter(), set(), set()
    minimum, maximum = None, 0
    in_height, in_envelope = 0, 0
    for row in records(path):
        (_, u, v), (w, f, g), (z, h, k) = row['square_roots']
        roots = (u, w, k, z, v, f, g, h)
        A, B, C, D, E, T, G, U = [r**3 for r in roots]
        assert min(roots) > 0 and len(set(roots)) == 8
        assert A + E == B + D and T == C + D - A and U == G + B - A
        key = hole_key(roots)
        keys.add(key)
        counts[row['source']] += 1
        core = tuple(sorted((u, v, w, z)))
        core_counts.add(core)
        height = max(roots)
        minimum = height if minimum is None else min(minimum, height)
        maximum = max(maximum, height)
        in_height += height <= 700
        in_envelope += height <= 700 and max(core) <= 180
    return {'records_by_source': dict(counts), 'distinct_primitive_hole_keys': len(keys),
            'distinct_recorded_cores': len(core_counts), 'min_height': minimum,
            'max_height': maximum, 'recorded_height_at_most_700': in_height,
            'recorded_height_at_most_700_and_core_at_most_180': in_envelope}


def integral_crossing_exposure(path):
    total_crossings, total_eight, crossing_hits = 0, 0, set()
    for band in records(path):
        total_crossings += band['equalities']
        total_eight += band['completions']['eight_cube']
        crossing_hits.update(tuple(row['crossing']) for row in band['found']
                             if row['kind'] == 'eight_cube')
    return {'crossings': total_crossings, 'crossings_with_recorded_eight': len(crossing_hits),
            'eight_records': total_eight}


def euler(path):
    keys, heights = set(), []
    for row in records(path):
        cells = row['cells']
        roots = tuple(Fraction(cells[name]) for name in ('a', 'c', 's', 'd', 'b', 's2', 'u', 'u2'))
        A, B, C, D, E, T, G, U = [r**3 for r in roots]
        assert min(roots) > 0 and len(set(roots)) == 8
        assert A + E == B + D and T == C + D - A and U == G + B - A
        key = hole_key(roots)
        keys.add(key)
        heights.append(max(key))
    return {'records': len(heights), 'distinct_primitive_hole_keys': len(keys),
            'min_height': min(heights), 'max_height': max(heights)}


if __name__ == '__main__':
    source = Path(sys.argv[1])
    print(json.dumps({
        'fixed_sum': fixed_sum(source / 'witness_fixed_sum.eight_cube.jsonl'),
        'euler': euler(source / 'witness_search_eight_cube_examples.jsonl'),
        'round11': integral_crossing_exposure(source / 'witness_fixed_sum.crossings_100000.jsonl'),
    }, indent=2))
