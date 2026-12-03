"""Certify both rational 3-isogeny images using the rank bounds and points.tsv."""
from collections import Counter
from csv import reader, writer
from fractions import Fraction
from math import isqrt, lcm
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
FOUNDATIONS = runpy.run_path(str(HERE.parent / 'foundations/check.py'))
search_zero = FOUNDATIONS['search_zero']
icbrt = FOUNDATIONS['icbrt']


def square(n):
    return n > 0 and isqrt(n)**2 == n


def multiply(left, right, k):
    a, b, n = left
    c, d, m = right
    return a*c + k*b*d, a*d + b*c, n*m


def is_cube(rep, k):
    a, b, n = map(Fraction, rep)
    assert a*a - k*b*b == n**3 and n
    if not b:
        return True  # a = (a/n)^3.
    scale = lcm(a.denominator, b.denominator, n.denominator)
    a, n = int(a*scale**3), int(n*scale**2)
    turn = isqrt(max(0, n))
    bound = 2*turn + icbrt(abs(2*a)) + 4
    f = lambda t: t**3 - 3*n*t - 2*a
    ranges = ((-bound, -turn-1, 1), (-turn, turn, -1), (turn+1, bound, 1))
    if n <= 0:
        ranges = ((-bound, bound, 1),)
    # The Cardano inverse works since b != 0, in either quadratic algebra.
    return any(next(search_zero(f, lo, hi, direction), None) is not None
               for lo, hi, direction in ranges)


def points(raw):
    raw = raw.strip()[2:-2]
    return [] if not raw else [tuple(map(Fraction, item.split(',')))
                               for item in raw.split('], [')]


def image_dimension(k, candidates):
    reps = []
    if square(k):
        # Split evaluation at (0, sqrt(k)). Normalize the norm to 1.
        z = Fraction(2*isqrt(k))
        reps.append(((z+1/z)/2, (z-1/z)/(2*isqrt(k)), 1))
    for x, y in candidates:
        assert y*y == x**3+k
        if x:
            reps.append((y, 1, x))
    subgroup = [(1, 0, 1)]
    dim = 0
    for rep in reps:
        translate = [multiply(rep, old, k) for old in subgroup]
        if any(is_cube(test, k) for test in translate):
            continue
        subgroup += translate + [multiply(rep, test, k) for test in translate]
        dim += 1
    return dim


def main():
    input_points = {}
    for name in ('points.tsv', 'more.tsv'):
        with (HERE / name).open() as source:
            for row in source:
                d, e, f = row.rstrip().split('\t')
                initial_e, initial_f = input_points.get(int(d), ([], []))
                input_points[int(d)] = initial_e + points(e), initial_f + points(f)
    counts = Counter()
    surviving = {}
    out = writer(sys.stdout, lineterminator='\n')
    out.writerow(['d', 'rank', 'E_image_dim', 'F_image_dim', 'status',
                  'requires_3_divides_v', 'requires_7_divides_v'])
    with (HERE.parent / 'ranksieve/ranks.csv').open() as source:
        for d, lo, hi in (map(int, row) for row in reader(source)):
            assert lo == hi
            if not hi:
                counts['rank zero'] += 1
                out.writerow([d, hi, '', '', 'rank zero', '', ''])
                continue
            e, f = input_points[d]
            a = image_dimension(16*d, e)
            b = image_dimension(-432*d, f)
            total = hi + square(d) + square(-3*d)
            assert a+b == total, (d, a, b, total)
            excluded = b == total
            status = 'E image zero' if excluded else 'survives'
            if d == -3:
                status = 'phase obstruction'
            if d in (36, 81, 144):
                status = 'square line field'
            if d == -147:
                status = 'cyclic line field'
            excluded = status != 'survives'
            counts[(status, 1 if d > 0 else -1, hi)] += 1
            if not excluded:
                surviving.setdefault((hi, 1 if d > 0 else -1), []).append(d)
            if excluded:
                needs3 = needs7 = ''
            else:
                residue = d % 9
                need = {1: b == 0, 5: a < 2, 6: a < 2 or b == 0}
                needs3 = int(need.get(residue, True))  # v_3(d) in 2..5 is also forbidden.
                needs7 = int(d % 7 in (2, 3, 6) or d % 7 == 4 and a < 2)
            out.writerow([d, hi, a, b, status, needs3, needs7])
    print('Counts:', dict(counts), file=sys.stderr)
    for key, values in sorted(surviving.items()):
        print(key, len(values), *values, file=sys.stderr)


if __name__ == '__main__':
    main()
