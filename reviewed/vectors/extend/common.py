"""Exact point operations and height certificates shared by the census."""
import ast
import csv
from fractions import Fraction
from functools import cache
from math import isqrt
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
VECTORS = HERE.parent
sys.path.insert(0, str(VECTORS / 'packet'))
from census import add, mul, neg, field, prime, reduce_point

HEIGHT_SUM = 386_576
DIRECTION_HEIGHT = Fraction(15047, 1000)
MIN_HEIGHT = Fraction(74, 1000)
LOG2_LO = Fraction(693147180559, 10**12)
LOG2_HI = Fraction(693147180560, 10**12)


def parse_gp(value):
    value = re.sub(r'-?\d+/\d+', lambda m: repr(m[0]), value)
    return ast.literal_eval(value)


def rows(path):
    with Path(path).open() as source:
        return list(csv.DictReader(source))


def rank_rows(paths):
    result = {}
    for path in paths:
        for line in Path(path).read_text().splitlines():
            d, lo, hi, e, f, u, v, t = map(parse_gp, line.split('\t'))
            assert d not in result
            assert len(u) == len(set(map(tuple, u)))
            for k, basis in ((16*d, u), (-432*d, v)):
                for x, y in (tuple(map(Fraction, p)) for p in basis):
                    assert y*y == x**3+k, (d, x, y)
            torsion = [None]
            if t[0] > 1:
                assert len(t[1]) == len(t[2]) == 1 and t[0] == t[1][0]
                torsion.extend(mul(tuple(map(Fraction, t[2][0])), j) for j in range(1, t[0]))
            assert len(set(torsion)) == t[0]
            result[d] = lo, hi, e, f, [tuple(map(Fraction, p)) for p in u], [tuple(map(Fraction, p)) for p in v], torsion
    return result


@cache
def height_interval(k, p, steps=5):
    # W = x^3/(4k), normalized duplication. Telescope the height inequalities.
    w = p[0]**3 / (4*k)
    for _ in range(steps):
        w = w * ((w-2) / (4*w+1))**3
    bits = max(abs(w.numerator), w.denominator).bit_length()
    scale = 6 * 4**steps
    return ((LOG2_LO*(bits-1)-3)/scale, (LOG2_HI*bits+2)/scale)


def integer_power_bound(square_bound):
    return isqrt(square_bound.numerator // square_bound.denominator)


def index_cap(lower):
    return integer_power_bound(HEIGHT_SUM / max(lower, MIN_HEIGHT))


def gp_point(p):
    return '[0]' if p is None else f'[{p[0]},{p[1]}]'


def gp_vector(points):
    return '[' + ','.join(map(gp_point, points)) + ']'


def write_csv(path, columns, records):
    with Path(path).open('w', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=columns, lineterminator='\n')
        writer.writeheader()
        writer.writerows(records)
