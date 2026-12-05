"""Apply the inherited arithmetic filters and validate the original census."""
import argparse
from collections import Counter
from math import isqrt
import runpy
from fractions import Fraction
from pathlib import Path
from common import VECTORS, parse_gp, rank_rows, rows, write_csv

IMAGES = runpy.run_path(str(VECTORS / 'shapes/images.py'))
image_dimension = IMAGES['image_dimension']
square = IMAGES['square']
SPECIAL = {-3: 'phase obstruction', 36: 'square line field',
           81: 'square line field', 144: 'square line field', -147: 'cyclic line field'}
LOCAL = {7: {2,3,6}, 13: {2,3,4,6,9,11}, 19: {4,6,8,9,12,18}, 37: {18,24,32}}
COLUMNS = 'd rank_lo rank_hi gp_rank_lo gp_rank_hi E_rank_lo E_rank_hi F_rank_lo F_rank_hi a_E_lo a_E_hi a_F_lo a_F_hi local_class_possible rank_floor_if_3_coprime multiplier_primes requires_v_gt_1 forces_full_zero_axis prepacket_status status'.split()


def sixthfree(d):
    return d and all(d % p**6 for p in range(2, isqrt(abs(d))+1) if p**6 <= abs(d))


def make_table(inputs, lines):
    table = []
    for d, (gp_lo, hi, e, f, ep, fp, _) in sorted(inputs.items()):
        lo=max(len(ep),len(fp))
        assert lo<=gp_lo<=hi, (d, lo, gp_lo, hi)
        epsilon = square(d) + square(-3*d)
        a = image_dimension(16*d, ep) if hi else 0
        b = image_dimension(-432*d, fp) if hi else 0
        amax = hi+epsilon-b
        bmax = hi+epsilon-a
        assert a <= amax and b <= bmax, (d, a, b, hi, epsilon)
        if hi and lo==hi and len(ep)==len(fp)==lo:
            assert a==amax and b==bmax, (d, a, b, hi, epsilon)
        # These are constraints on D=d*v^6 when 3 does not divide v.
        residue = d % 9
        floor = {1: 1 if square(d) else 2, 5: 2, 6: 2 if square(-3*d) else 3}.get(residue)
        needs3 = floor is None or hi < floor or {1: bmax<1, 5: amax<2, 6: amax<2 or bmax<1}[residue]
        primes = [p for p, forbidden in LOCAL.items() if not any(
            (d*pow(v,6,p)) % p not in forbidden for v in range(1,p))]
        if d%7==4 and amax<2:
            primes.append(7)
        if d%4!=1:
            primes.append(2)
        if needs3:
            primes.append(3)
        if d in (49,169):
            primes.append(isqrt(d))
        status = ('rank zero' if not hi else lines.get(d, SPECIAL.get(d)) or
                  ('E image zero' if amax==0 else 'survives'))
        table.append(dict(zip(COLUMNS, (d,lo,hi,gp_lo,hi,*e,*f, a if hi else '', amax if hi else '',
            b if hi else '', bmax if hi else '', 1, floor if floor else '',
            ' '.join(map(str,sorted(set(primes)))), int(hi==1) if status=='survives' else '',
            int(amax==1) if status=='survives' else '', status, status))))
    return table


def baseline(table, certificates):
    old = {int(r['d']):r for r in rows(VECTORS / 'shapes/sextic.csv')}
    selected = [r for r in table if abs(r['d'])<=200]
    assert {r['d'] for r in selected} == set(old) and len(selected)==394
    prior_certs = {int(r['d']) for r in rows(VECTORS / 'packet/certificates.csv')}
    assert len(prior_certs)==116
    for r in selected:
        original = old[r['d']]
        assert r['rank_lo']==r['rank_hi']==int(original['rank']), (r, original)
        assert r['prepacket_status']==original['status'], (r, original)
        assert str(r['a_E_lo'])==str(r['a_E_hi'])==original['E_image_dim'], (r, original)
        assert str(r['a_F_lo'])==str(r['a_F_hi'])==original['F_image_dim'], (r, original)
        if r['prepacket_status']=='survives':
            assert (r['d'] in prior_certs)==(r['rank_lo']==1)
            for prime in (3,7):
                if r['d']!=49 or prime!=7:
                    assert (str(prime) in r['multiplier_primes'].split())==bool(int(original[f'requires_{prime}_divides_v'])), (r, original)
                else:
                    assert '7' in r['multiplier_primes'].split()
    if certificates is not None:
        assert set(prior_certs) <= certificates
        actual = {r['d']:r['rank_lo'] for r in selected if r['status']=='survives'}
        expected = {d:int(r['rank']) for d,r in old.items() if r['status']=='survives' and int(r['rank'])>=2}
        assert actual==expected and Counter(actual.values())=={2:34,3:1}
    print('Baseline checked: 394 classes; 151 before packet filter; 116 rank-one certificates and 35 higher-rank candidate classes.' , flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('bound', type=int)
    parser.add_argument('output')
    parser.add_argument('ranks', nargs='+')
    parser.add_argument('--lines', type=Path)
    parser.add_argument('--packets', type=Path, nargs='+')
    args = parser.parse_args()
    inputs = rank_rows(args.ranks)
    assert set(inputs)=={d for d in range(-args.bound,args.bound+1) if sixthfree(d)}
    lines = {int(r['d']): r['exclusion'] for r in rows(args.lines) if r['exclusion']} if args.lines else {}
    table = make_table(inputs, lines)
    certified = None
    if args.packets:
        packets = {int(r['d']):r for file in args.packets for r in rows(file) if r['stage']=='rank1'}
        certified = {d for d,r in packets.items() if int(r['physical_survivors'])==0}
        for r in table:
            if r['prepacket_status']!='survives':
                continue
            d = r['d']
            if d in certified:
                assert r['rank_lo']==r['rank_hi']==1
                r['status'] = 'rank-one packet exclusion'
            elif r['rank_lo']!=r['rank_hi']:
                r['status'] = 'rank unresolved'
            elif r['rank_lo']==1:
                r['status'] = 'rank-one packet unresolved'
    baseline(table, certified)
    write_csv(args.output, COLUMNS, table)
    print(Counter(r['status'] for r in table))


if __name__ == '__main__':
    main()
