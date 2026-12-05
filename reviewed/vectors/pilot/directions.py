"""Expand the exact rational 3-isogeny image from the extend census."""
import csv
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
EXTEND = ROOT.parent / 'extend'
sys.path.append(str(EXTEND))
from common import rank_rows  # noqa: E402
from line_fields import cubefree, prime_support, projective  # noqa: E402


def directions(low, high):
    with (EXTEND / 'survivors.csv').open() as source:
        census = [r for r in csv.DictReader(source) if low < abs(int(r['d'])) <= high]
    ranks = rank_rows([EXTEND / 'rank-witnesses.tsv'])
    for r in sorted(census, key=lambda r: (abs(int(r['d'])), int(r['d']))):
        d = int(r['d'])
        dim = int(r['a_E_lo'])
        assert dim == int(r['a_E_hi'])
        assert (r['forces_full_zero_axis'] == '1') == (dim == 1)
        sq = d > 0 and isqrt(d)**2 == d
        cy = d < 0 and isqrt(-3*d)**2 == -3*d
        k = 16*d
        representatives = projective(k, ranks[d][4])
        assert len(representatives) == (3**dim-1)//2, d
        for i, (a, b, n) in enumerate(representatives, 1):
            assert a*a-k*b*b == n**3
            a, b, n = map(Fraction, (a, b, n))
            m = companion = None
            poly = f'y^3-3*({n})*y-2*({a})'
            if sq:
                support = prime_support(2*isqrt(k))
                m = cubefree(a+b*isqrt(k), support)
                companion = cubefree(m*m, support)
                assert min(m, companion) > 1
                poly = f'y^3-{m}'
            yield dict(d=d, direction=i, a_E=dim, a_F=int(r['a_F_lo']),
                       rational_rank=r['rank_lo'], representative=f'{a} {b} {n}',
                       trace_polynomial=poly, kind='square' if sq else 'cyclic' if cy else 'S3',
                       m=m, companion=companion)


if __name__ == '__main__':
    lo, hi = map(int, sys.argv[1:]) if len(sys.argv) > 1 else (200, 1000)
    rows = list(directions(lo, hi))
    writer = csv.DictWriter(sys.stdout, rows[0], lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
