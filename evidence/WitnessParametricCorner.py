#!/usr/bin/env python3
"""Recognize Euler/elliptic sections in the 4,315 saved eight-cube forms."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path


def euler(a, b, c, d):
    mu = (a + b) / (c + d)
    x, y = a - b, c - d
    den = x + mu * y
    scale = 2 * (1 - mu**3) / den
    p = (mu**2 * x + y) / den
    q = scale * (c + d) / 6
    assert mu == p**2 + 3 * q**2
    assert tuple(scale * r for r in (a, b, c, d)) == (
        1 - (p - 3 * q) * mu, -1 + (p + 3 * q) * mu,
        p + 3 * q - mu**2, -p + 3 * q + mu**2,
    )
    return p, q, mu


def weierstrass(gap, start, end):
    return 12 * gap / (end - start), -36 * gap * (start + end) / (end - start)


def add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if y == -v:
            return None
        slope = 3 * x**2 / (2 * y)
    else:
        slope = (v - y) / (u - x)
    rx = slope**2 - x - u
    return rx, slope * (x - rx) - y


def multiples(point, bound):
    result = {0: None, 1: point, -1: (point[0], -point[1])}
    for n in range(2, bound + 1):
        current = add(result[n - 1], point)
        result[n] = current
        result[-n] = None if current is None else (current[0], -current[1])
    return result


def locate(first, second, target, bound):
    first, second = multiples(first, bound), multiples(second, bound)
    return [(m, n) for m, n in product(first, second)
            if add(first[m], second[n]) == target]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('forms', type=Path)
    parser.add_argument('--bound', type=int, default=2)
    parser.add_argument('--matches', type=Path, required=True)
    args = parser.parse_args()
    form_keys = set()
    chart_groups = {name: defaultdict(set) for name in ('mu', 'slope0', 'slope1')}
    section_counts = Counter()
    pair_counts = Counter()
    match_rows = []
    for line in args.forms.read_text().splitlines():
        form = json.loads(line)
        _, u, v = form['square_roots'][0]
        w, f, g = form['square_roots'][1]
        z, h, k = form['square_roots'][2]
        a, b, c, d, row0, row1, col0, col1 = map(Q, (w, z, u, v, h, g, k, f))
        key = tuple(map(int, (a, b, c, d, row0, row1, col0, col1)))
        assert key not in form_keys
        form_keys.add(key)
        p, q, mu = euler(a, b, c, d)
        crossing = (a / d, b / d, c / d)
        for name, value in (('mu', mu), ('slope0', p / q), ('slope1', (p - 1) / q)):
            chart_groups[name][value].add(crossing)
        row_gap, col_gap = c**3 - a**3, d**3 - a**3
        assert row1**3 - row0**3 == row_gap
        assert col1**3 - col0**3 == col_gap
        assert row0**3 + col0**3 - a**3 == Q(form['corner'])
        row = locate(weierstrass(row_gap, a, c), weierstrass(row_gap, d, b),
                     weierstrass(row_gap, row0, row1), args.bound)
        col = locate(weierstrass(col_gap, a, d), weierstrass(col_gap, c, b),
                     weierstrass(col_gap, col0, col1), args.bound)
        section_counts[bool(row), bool(col)] += 1
        if row and col:
            pair_counts.update(product(row, col))
        if row or col:
            match_rows.append(dict(roots=key, p=str(p), q=str(q), mu=str(mu),
                                   slope1=str((p - 1) / q), row=row, col=col,
                                   corner=form['corner'], noncube_prime=form['noncube_prime']))
    with args.matches.open('w') as stream:
        for entry in match_rows:
            print(json.dumps(entry), file=stream)
    print('forms', len(form_keys), 'axis matches', sorted(section_counts.items()))
    print('pairs', sorted(pair_counts.items()))
    for name, groups in chart_groups.items():
        repeated = sorted(((len(v), str(k)) for k, v in groups.items() if len(v) > 1),
                          reverse=True)
        print(name, 'distinct', len(groups), 'repeated', len(repeated), 'leaders', repeated[:10])


if __name__ == '__main__':
    main()
