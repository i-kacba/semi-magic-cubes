"""Merge disjoint census chunks with explicit extra Mordell–Weil witnesses."""
import argparse
from pathlib import Path


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('paths',nargs='+')
    parser.add_argument('--recovered',nargs='*',default=[])
    args=parser.parse_args()
    records={}
    for path in args.paths:
        for row in Path(path).read_text().splitlines():
            d=int(row.split('\t',1)[0])
            assert d not in records
            records[d]=row
    for path in args.recovered:
        for row in Path(path).read_text().splitlines():
            d=int(row.split('\t',1)[0])
            old=records[d].split('\t')
            current=row.split('\t')
            assert old[:5]==current[:5] and current[5]!='[]' and current[6]!='[]'
            if old[5]=='[]':
                records[d]=row
    for d in sorted(records):
        print(records[d])


if __name__ == '__main__':
    main()
