"""Generate or replay explicit identity-disk witnesses at every prime in the audit."""
import argparse
import csv
import json
import subprocess
import tempfile
from collections import Counter
from functools import lru_cache
from ast import literal_eval
import jobs
from replay import parse_rows,table

@lru_cache(maxsize=None)
def inert_counts(p):
    # A separable cubic section is irreducible precisely when no point is rational.
    plane=[(1,b,c) for b in range(p) for c in range(p)]+[(0,1,c) for c in range(p)]+[(0,0,1)]
    curve=[(x,y,z) for x,y,z in plane if (x**3+y**3+z**3)%p==0]
    counts=Counter()
    for a,b,c in plane:
        disc=((a**3+b**3-c**3)**2-4*a**3*b**3)%p
        if disc and all((a*x+b*y+c*z)%p for x,y,z in curve):
            counts[pow(disc,(p-1)//6,p)]+=1
    return counts

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    rows=[]
    for d,r in jobs.census().items():
        two=parse_rows(json.loads(jobs.record('local',d).read_text()))
        three=parse_rows(json.loads(jobs.record('local3',d).read_text()))
        for a,b in zip(two[:-1],three[1:-1]):
            assert a[1]==b[1]
            f=max(literal_eval(a[2]))
            rows.append(dict(d=d,p=int(a[1]),f=f,exponents=a[3],two_masks=a[-1],three_masks=b[-1]))
    with tempfile.NamedTemporaryFile(mode='w',suffix='.gp',dir=jobs.ROOT) as inp:
        inp.write('default(nbthreads,1);setrand(67123);\n')
        for r in rows:inp.write('print(flexcert({d},{p},{f}));\n'.format(**r))
        inp.write('quit\n');inp.flush()
        run=subprocess.run([jobs.GP,'-fq','flex.gp',inp.name],cwd=jobs.ROOT,stdin=subprocess.DEVNULL,capture_output=True,text=True,check=True)
    assert not run.stderr,run.stderr
    result=run.stdout.splitlines();assert len(result)==len(rows)
    for r,s in zip(rows,result):
        r['flex_parameters'],r['flex_unit']=literal_eval(s)
        p=r['p']
        r['regular_inert_lines']=inert_counts(p)[pow(r['d'],(p-1)//6,p)] if r['f']==3 and p in jobs.PROBES else ''
    table(jobs.ROOT/'prime-rows.csv',rows,args.write)
    print('Verified',len(rows),'identity-disk witnesses')
if __name__=='__main__':main()
