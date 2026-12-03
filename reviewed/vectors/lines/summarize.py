"""Summarize the line calculations and check the new residue exclusion."""
import csv
from collections import Counter
from math import isqrt
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent


def read(name):
    with (HERE / name).open() as file:
        return list(csv.DictReader(file))


lines = read('control_results.csv')
direct = read('rootno_crosscheck.csv')
assert len(lines) == 800 and len(direct) == 60
by_label = {(r['grid'], r['permutation']): r for r in lines}
for row in direct:
    match = by_label[row['grid'], row['permutation']]
    assert row['root_number'] == match['root_number']

for row in lines:
    d = int(row['D'])
    sign = 1 if d > 0 else -1
    if d % 9 in (1, 5, 6):
        assert int(row['root_number']) == sign * (1 if d % 9 == 1 else -1)

signs = Counter(('D>0' if int(r['D']) > 0 else 'D<0', r['root_number']) for r in lines)
heights = [float(r['height_pari']) / 6 for r in lines]
print('sign counts:', sorted(signs.items()))
print('unramified:', sum(r['f'] == '1' for r in lines))
print('absolute height min, max, mean:', min(heights), max(heights), mean(heights))
print('minimum absolute cubic discriminant:', min(abs(int(r['disc'])) for r in lines))

tested = Counter()
with (HERE.parent / 'ranksieve' / 'ranks.csv').open() as file:
    for d, lower, upper in (map(int, row) for row in csv.reader(file)):
        if d % 9 != 6:
            continue
        cyclic = d < 0 and isqrt(-3 * d) ** 2 == -3 * d
        assert upper < 3 - cyclic
        tested[cyclic] += 1
print('excluded rank-table rows (nonsquare, cyclic):', tested[False], tested[True])
