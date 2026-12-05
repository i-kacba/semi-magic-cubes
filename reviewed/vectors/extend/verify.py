"""Cross-check the C++ pair scan with the existing Python sieve and audit coverage."""
from collections import Counter
from fractions import Fraction
from math import gcd
from common import VECTORS, index_cap, rows
from packets import saturation
import census


def main():
    baseline=rows('packets-baseline.csv')
    original=rows(VECTORS/'packet/certificates.csv')
    assert {r['d'] for r in baseline}=={r['d'] for r in original} and len(baseline)==116
    assert all(int(r['triples_mod_p_and_q'])==0 for r in baseline)
    classes={r['d']:r for r in rows('classes.csv')}
    rank1=baseline+rows('packets-rank1.csv')+rows('packets-recovered.csv')
    assert {r['d'] for r in rank1}=={d for d,r in classes.items() if r['rank_lo']==r['rank_hi']=='1'}
    assert len({r['d'] for r in rank1})==len(rank1)
    assert all(int(r['index_cap'])==index_cap(Fraction(r['height_lo'])) for r in rank1)
    assert sorted(int(r['d']) for r in rank1 if r['physical_survivors']!='0')==[]
    cyclic=rows('packets-cyclic.csv')
    directions=rows('directions.csv')
    assert [(r['d'],r['vector']) for r in cyclic]==[(r['d'],r['vector']) for r in directions]
    assert len(set((r['d'],r['vector']) for r in cyclic))==len(cyclic)
    assert all(gcd(*map(int,r['vector'].split()))==1 for r in directions)
    counts=rows('direction-counts.csv')
    assert {r['d']:int(r['direction_count']) for r in counts}==Counter(r['d'] for r in cyclic)
    assert {r['d'] for r in counts}=={d for d,r in classes.items() if abs(int(d))<=200 and r['status']=='survives'}
    assert all(r['triples_mod_p_and_q']=='0' for r in cyclic)
    print(len(baseline), 'historical rank-one certificates and',len(cyclic),'directions verified',flush=True)
    torsion={d:t for path in ('saturation-baseline.tsv','saturation-rank1.tsv','saturation-recovered.tsv') for d,_,_,t in saturation(path)}
    rank1_by_class={int(r['d']):r for r in rank1}
    for d in (5,49,432):
        row=rank1_by_class[d]
        point=Fraction(row['Gx']),Fraction(row['Gy'])
        p,q,first,second=census.sieve(point,16*d,torsion[d],int(row['index_cap']))
        assert (p,q,first,len(second))==tuple(int(row[k]) for k in ('p','q','triples_mod_p','triples_mod_p_and_q'))
        print('Python sieve control:',d,p,q,first,len(second),flush=True)


if __name__ == '__main__':
    main()
