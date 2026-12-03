"""Exact fixed divisors for nine rectangle congruences, in pair order 01, 12, 02."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import argparse
import hashlib
import json


PAIRS = ((0, 1), (1, 2), (0, 2))
FORMS = (
    (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0),
    (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1),
    (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1),
)
CONTROL = ((4, 1, 1), (4, 2, 1), (1, 1, 4))


def dot(row, column):
    return sum(a * b for a, b in zip(row, column, strict=True))


def table(values):
    flat = tuple(values)
    assert len(flat) == 9
    return flat[:3], flat[3:6], flat[6:]


def normalize(raw):
    return table(m // gcd(m, 6) for row in raw for m in row)


def original(moduli):
    return lcm(*(gcd(moduli[i][j] * moduli[k][l], moduli[i][l] * moduli[k][j])
                 for i, k in PAIRS for j, l in PAIRS))


def bezout(a, b):
    r, next_r, s, next_s, t, next_t = a, b, 1, 0, 0, 1
    while next_r:
        q = r // next_r
        r, next_r = next_r, r - q * next_r
        s, next_s = next_s, s - q * next_s
        t, next_t = next_t, t - q * next_t
    return (r, s, t) if r >= 0 else (-r, -s, -t)


def row_operations(row):
    operations = []
    a = row[0]
    for j in range(1, 4):
        b = row[j]
        if b:
            g, s, t = bezout(a, b)
            operations.append((j, s, t, -b // g, a // g))
            a = g
    return operations


def basis(moduli, certificate=None):
    """Return basis columns and replayable unimodular operations for each row."""
    cols = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    steps = []
    if certificate is None:
        certificate = [None] * 9
    flat = tuple(m for row in moduli for m in row)
    for form, modulus, operations in zip(FORMS, flat, certificate, strict=True):
        if modulus <= 0:
            raise ValueError('each modulus must be positive')
        row = tuple(dot(form, col) for col in cols)
        if operations is None:
            operations = row_operations(row)
        for j, s, t, u, v in operations:
            if not (1 <= j < 4 and s * v - t * u == 1):
                raise ValueError('certificate must use unimodular column operations')
            left, right = cols[0], cols[j]
            cols[0] = tuple(s * a + t * b for a, b in zip(left, right, strict=True))
            cols[j] = tuple(u * a + v * b for a, b in zip(left, right, strict=True))
        g, *tail = (dot(form, col) for col in cols)
        if any(tail):
            raise ValueError('certificate must clear all but the first row entry')
        period = modulus // gcd(modulus, g)
        cols[0] = tuple(period * a for a in cols[0])
        steps.append(operations)
    return cols, steps


def q(vector):
    x, y, z, w = vector
    return x * w - y * z


def charges(cols):
    diagonal = [q(col) for col in cols]
    cross = [q(tuple(a + b for a, b in zip(left, right, strict=True))) - q(left) - q(right)
             for left, right in combinations(cols, 2)]
    return diagonal, cross


def compare(moduli, show=False):
    cols, certificate = basis(moduli)
    assert basis(moduli, certificate)[0] == cols
    assert all(dot(form, col) % modulus == 0 for col in cols
               for form, modulus in zip(FORMS, (m for row in moduli for m in row), strict=True))
    diagonal, cross = charges(cols)
    old, exact = original(moduli), gcd(*diagonal, *cross)
    assert exact > 0 and exact % old == 0
    if show:
        print(f'normalized={moduli} old={old} exact={exact} columns={cols} Q={diagonal} polar={cross}')
        print(f'  row operations (j,s,t,u,v): {certificate}')
    return old, exact


def boxes(roots):
    return [(roots[i][j], roots[i][l], roots[k][j], roots[k][l])
            for i, k in PAIRS for j, l in PAIRS]


def mixed(box):
    a, b, c, d = box
    return b + c - a - d


def inert_product(horizontal, vertical):
    rest = gcd(horizontal, vertical)
    assert rest > 0
    product = 1
    p = 2
    while p * p <= rest:
        if rest % p == 0:
            while rest % p == 0:
                rest //= p
            if p % 3 == 2:
                product *= p ** (valuation(horizontal, p) + valuation(vertical, p))
        p = 3 if p == 2 else p + 2
    if rest % 3 == 2:
        product *= rest ** (valuation(horizontal, rest) + valuation(vertical, rest))
    return product


def valuation(value, prime, cap=None):
    if value == 0:
        assert cap is not None
        return cap
    order = 0
    while value % prime == 0 and (cap is None or order < cap):
        order += 1
        value //= prime
    return order


def partial_modulus(box):
    if None in box:
        return 6
    r = gcd(*box)
    a, b, c, d = (x // r for x in box)
    assert a**3 + d**3 == b**3 + c**3
    p = inert_product(b**3 - a**3, c**3 - a**3)
    modulus = r * lcm(6, p)
    assert mixed(box) % modulus == 0
    return modulus


def lift_southeast(roots, ninth, precision, cubes):
    two_power = 2**precision
    root = cubes.get(ninth % two_power)
    if root is None:
        return None
    # CRT with r^3 == r (mod 3). The lift represents a root modulo 3*2^precision.
    root += two_power * ((ninth - root) * pow(two_power, -1, 3) % 3)
    return [roots[0], roots[1], [*roots[2][:2], root]]


def local_modulus(box, precision):
    a, b, c, d = box
    assert (a**3 + d**3 - b**3 - c**3) % (3 * 2**precision) == 0
    r = min(valuation(x, 2, precision) for x in box)
    reduced_precision = precision - 3 * r
    if reduced_precision < 1:
        return 6
    a, b, c, d = (x // 2**r for x in box)
    h = valuation(b**3 - a**3, 2, reduced_precision)
    v = valuation(c**3 - a**3, 2, reduced_precision)
    exponent = min(h + v, reduced_precision) if h and v else 1
    modulus = 3 * 2**(r + exponent)
    assert mixed(box) % modulus == 0
    return modulus


def read_examples(path):
    for line, text in enumerate(path.read_text().splitlines(), 1):
        item = json.loads(text)
        cells = item['cells']
        rational = [Fraction(cells[key]) for key in ('a', 'c', 's', 'd', 'b', 's2', 'u', 'u2')]
        scale = lcm(*(x.denominator for x in rational))
        ints = [int(x * scale) for x in rational]
        common = gcd(*ints)
        ints = [x // common for x in ints]
        scale = Fraction(scale, common)
        roots = [ints[:3], ints[3:6], [*ints[6:], None]]
        ninth = ints[6]**3 + ints[2]**3 - ints[0]**3
        assert ninth == scale**3 * Fraction(item['ninth_value'])
        assert not item['ninth_is_cube'] and len(set(ints)) == 8 and min(ints) > 0
        yield line, roots, ninth


def report(label, counts, nontrivial, examples):
    gains = dict(sorted(counts.items()))
    print(f'{label}: {sum(counts.values())} systems; original > 1 in {nontrivial}; gains {gains}')
    for gain, (line, roots, moduli, old, exact) in sorted(examples.items()):
        print(f'  gain {gain}, line {line}: roots={roots} moduli={moduli} old={old} exact={exact}')


def run_examples(path):
    print('Synthetic control')
    assert compare(CONTROL, show=True) == (4, 8)
    point = (8, 2, 4, 2)
    assert min(point) > 0 and q(point) == 8
    assert all(dot(form, point) % modulus == 0
               for form, modulus in zip(FORMS, (m for row in CONTROL for m in row), strict=True))
    print(f'  positive={point}, Q={q(point)}')

    precision = 12
    cubes = {root**3 % 2**precision: root for root in reversed(range(2**precision))}
    print(f'{path.name} SHA-256 {hashlib.sha256(path.read_bytes()).hexdigest()}')
    partial, local = Counter(), Counter()
    partial_examples, local_examples = {}, {}
    absent = partial_nontrivial = local_nontrivial = 0
    for line, roots, ninth in read_examples(path):
        raw = table(partial_modulus(box) for box in boxes(roots))
        n = normalize(raw)
        old, exact = compare(n)
        assert original(raw) == 36 * old
        partial[exact // old] += 1
        partial_nontrivial += old > 1
        if exact // old not in partial_examples or old > partial_examples[exact // old][3]:
            partial_examples[exact // old] = line, roots, n, old, exact

        lifted = lift_southeast(roots, ninth, precision, cubes)
        if lifted is None:
            absent += 1
            continue
        rects = boxes(lifted)
        raw = table(local_modulus(box, precision) for box in rects)
        n = normalize(raw)
        old, exact = compare(n)
        assert original(raw) == 36 * old
        point = tuple(mixed(rects[i]) // 6 for i in (0, 1, 3, 4))
        assert table(dot(form, point) for form in FORMS) == table(mixed(box) // 6 for box in rects)
        assert q(point) % exact == 0
        local[exact // old] += 1
        local_nontrivial += old > 1
        if exact // old not in local_examples or old > local_examples[exact // old][3]:
            local_examples[exact // old] = line, lifted, n, old, exact

    report('Partial exact eight-cube data (five rectangles)', partial, partial_nontrivial, partial_examples)
    report(f'Complete local lifts modulo {3 * 2**precision}', local, local_nontrivial, local_examples)
    print(f'No southeast cube residue at this precision: {absent}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('moduli', type=int, nargs='*', help='nine raw moduli in row-major order')
    parser.add_argument('--normalized', action='store_true', help='read normalized moduli')
    parser.add_argument('--examples', type=Path, help='replay the control and eight-cube data')
    args = parser.parse_args()
    if args.examples is not None:
        if args.moduli or args.normalized:
            parser.error('--examples takes a data file and no moduli')
        run_examples(args.examples)
        return
    if len(args.moduli) != 9 or min(args.moduli) <= 0:
        parser.error('expected nine positive moduli')
    given = table(args.moduli)
    n = given if args.normalized else normalize(given)
    _, exact = compare(n, show=True)
    raw = table(6*m for row in n for m in row) if args.normalized else given
    old_raw = original(raw)
    assert 36 * exact % old_raw == 0
    print(f'raw original={old_raw}, exact on 6Λ={36 * exact}')


if __name__ == '__main__':
    main()
