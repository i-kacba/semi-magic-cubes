"""Recompute the trace-refined 3-mask from saved certified bases, including point removal."""
import argparse,concurrent.futures,json,tempfile
from pathlib import Path
import jobs
from extra import CASES
from replay import parse_rows
def main():
    a=argparse.ArgumentParser();a.add_argument('--write',action='store_true');a.add_argument('--ds',nargs='*',type=int);a=a.parse_args()
    rows=jobs.census()
    for d,g,arm in CASES:
        if arm=='three':rows[d]=dict(g=g,G='[]',primes=[])
    if a.ds:rows={d:r for d,r in rows.items() if d in a.ds}
    original=jobs.STORE
    with tempfile.TemporaryDirectory(dir=jobs.ROOT) as temp:
        jobs.STORE=Path(temp)
        for phase in ('two','three'):(jobs.STORE/phase).symlink_to(original/phase,target_is_directory=True)
        def run(dr):
            d,r=dr
            jobs.job('local3',d,r,125)
            p=jobs.record('local3',d);z=json.loads(p.read_text());assert z['ok']
            prev=original/'local3'/f'{d}.json'
            if not a.write:assert z['out']==json.loads(prev.read_text())['out']
            if r['G']!='[]':
                p.rename(p.with_suffix('.audit'))
                jobs.job('local3',d,dict(r,G='[]'),125)
                bare=parse_rows(json.loads(p.read_text()))
                assert [(v[1],v[-1]) for v in bare if v[0]=='p']==[(v[1],v[-1]) for v in parse_rows(z) if v[0]=='p']
            if a.write:
                out=prev.with_suffix('.tmp');out.write_text(json.dumps(z)+'\n');out.replace(prev)
        with concurrent.futures.ThreadPoolExecutor(2) as pool:list(pool.map(run,rows.items()))
    print('Trace and witness-removal check:',len(rows),'fields')
if __name__=='__main__':main()
