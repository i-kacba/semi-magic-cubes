"""Write candidate lists and survival statistics from the complete census."""
import argparse
from collections import Counter
from pathlib import Path
from common import rows, write_csv


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('table')
    parser.add_argument('bounds', type=int, nargs='+')
    args=parser.parse_args()
    classes=rows(args.table)
    survivors=[r for r in classes if r['status']=='survives']
    unresolved=[r for r in classes if r['rank_lo']!=r['rank_hi'] or r['status']=='rank-one packet unresolved']
    out=Path(args.table).resolve().parent
    write_csv(out/'survivors.csv', list(classes[0]), survivors)
    write_csv(out/'unresolved.csv', list(classes[0]), unresolved)
    stats=[]
    hist=[]
    for bound in args.bounds:
        in_range=[r for r in classes if abs(int(r['d']))<=bound]
        kept=[r for r in survivors if abs(int(r['d']))<=bound]
        open_count=sum(r['status'] in ('rank unresolved','rank-one packet unresolved') for r in in_range)
        total=len(in_range)
        stats.append(dict(bound=bound, classes=total, survivors=len(kept), open=open_count,
                          survivor_fraction=f'{len(kept)/total:.8f}',
                          retained_fraction=f'{(len(kept)+open_count)/total:.8f}'))
        triplets=Counter((r['rank_lo'],r['a_E_lo'],r['a_F_lo']) for r in kept)
        assert all(r['rank_lo']==r['rank_hi'] and r['a_E_lo']==r['a_E_hi'] and r['a_F_lo']==r['a_F_hi'] for r in kept)
        hist.extend(dict(bound=bound,rank=r,a_E=a,a_F=b,classes=n) for (r,a,b),n in sorted(triplets.items()))
    write_csv(out/'survival.csv',list(stats[0]),stats)
    write_csv(out/'distribution.csv',list(hist[0]),hist)


if __name__ == '__main__':
    main()
