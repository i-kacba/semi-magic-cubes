"""Build the rank-one tests from verified rational witnesses and both descent bounds."""
from pathlib import Path
HERE=Path(__file__).resolve().parent
def rows(f): return [r.split('|') for r in (HERE/f).read_text().splitlines()]
p3,p2,w=map(rows,('descent.txt','two.txt','witnesses.txt'))
assert len(p3)==len(p2)==len(w)==41
jobs={'inert':[],'other':[]}
for j,(a,b,c) in enumerate(zip(p3,p2,w),1):
    assert a[:3]==b[:3]==c[:3]
    if c[-1]=='[]': continue
    assert min(int(a[7]),int(b[-1]))>=1
    if min(int(a[7]),int(b[-1]))!=1: continue
    for name,method,bound in (('inert','probe',109),('other','other',73)):
        jobs[name].append(f'forprime(p=7,{bound},if(p%3==1,{method}(data[{j}],{c[-1]},p)));')
for name,body in jobs.items():
    (HERE/f'{name}census.gp').write_text('\n'.join(body+['quit','']))
