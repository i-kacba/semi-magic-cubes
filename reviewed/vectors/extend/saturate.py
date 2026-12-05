"""Give PARI an unconditional bound on the Mordell–Weil index."""
import argparse
from fractions import Fraction
from math import prod
from common import MIN_HEIGHT, gp_vector, height_interval, integer_power_bound, rank_rows, rows


def saturation_prime_bound(d, basis):
    # Square the covolume bounds to avoid floating-point operations.
    rank = len(basis)
    divisor = {1: Fraction(1), 2: Fraction(9,16), 3: Fraction(1,4)}[rank]
    return integer_power_bound(prod(height_interval(16*d, p)[1] for p in basis)
                               / (divisor * MIN_HEIGHT**rank))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('table')
    parser.add_argument('ranks', nargs='+')
    parser.add_argument('--stage', choices=('baseline', 'rank1', 'cyclic'), required=True)
    parser.add_argument('--only', type=int, nargs='+')
    args = parser.parse_args()
    initial = rank_rows(args.ranks)
    print('default(nbthreads,1); default(parisizemax,256000000);')
    for row in rows(args.table):
        d = int(row['d'])
        if args.only and d not in args.only:
            continue
        lo, hi, _, _, basis, _, torsion = initial[d]
        if lo != hi or not lo or len(basis)!=lo:
            continue
        selected = {
            'baseline': abs(d)<=200 and lo==1 and row['prepacket_status']=='survives',
            'rank1': lo==1 and (abs(d)>200 or row['prepacket_status']!='survives'),
            'cyclic': abs(d)<=200 and lo>=2 and row['prepacket_status']=='survives',
        }[args.stage]
        if not selected:
            continue
        bound = saturation_prime_bound(d, basis)
        assert bound>=1
        print(f'E=ellinit([0,{16*d}]); U={gp_vector(basis)};')
        print(f'V=ellsaturation(E,U,{bound+1}); if(#V!=#U,error("saturation"));')
        print(f'print({d},"\\t",{bound},"\\t",V,"\\t",{gp_vector(torsion)});')


if __name__ == '__main__':
    main()
