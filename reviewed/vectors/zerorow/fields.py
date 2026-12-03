"""Emit one trace polynomial for each projective line in the rational cell image."""
from csv import DictReader
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent / 'shapes/images.py'))
with (HERE.parent / 'zeroaxis/sextic.csv').open() as source:
    wanted = {int(r['d']): int(r['a_E']) for r in DictReader(source)
              if int(r['rank']) >= 2 and r['unconditional'] == '1'}
points = {}
for file in ('points.tsv', 'more.tsv'):
    for row in (HERE.parent / 'shapes' / file).read_text().splitlines():
        d, e, _ = row.split('\t')
        points.setdefault(int(d), []).extend(S['points'](e))
print('data=[' + '\\')
lines = []
for d, dim in wanted.items():
    k = 16*d
    generated = [(1, 0, 1)]
    basis = []
    for x, y in points[d]:
        assert y*y == x**3 + k
        r = (y, 1, x)
        if any(S['is_cube'](S['multiply'](r, t, k), k) for t in generated):
            continue
        new = [S['multiply'](r, t, k) for t in generated]
        generated += new + [S['multiply'](r, t, k) for t in new]
        basis.append(r)
    assert len(basis) == dim
    projective = basis[:]
    if dim == 2:
        a, b = basis
        projective += [S['multiply'](a,b,k), S['multiply'](a,S['multiply'](b,b,k),k)]
    for i, (a, b, n) in enumerate(projective,1):
        assert a*a-k*b*b==n**3 and not S['is_cube']((a,b,n),k)
        lines.append(f'[{d},{i},y^3-3*({n})*y-2*({a})]')
print(',\\\n'.join(lines) + '];')
