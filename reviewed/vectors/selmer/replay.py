"""Recompute certificate summaries, or freshly check exact GP arithmetic."""
import argparse
import concurrent.futures
import csv
import json
import tempfile
from ast import literal_eval
from collections import Counter
from pathlib import Path
import jobs

ROOT=jobs.ROOT
def parse_rows(dat):
    return [s.split('|') for s in dat['out'].splitlines()]
def txtset(bits):
    # The final bucket repeats forever.
    tail=len(bits)-1
    assert bits[tail]
    while tail and bits[tail-1]: tail-=1
    return ','.join([*(str(i) for i in range(tail) if bits[i]),f'>={tail}'])
def projected(rows,n):
    emax=max((v[0] for _,v in rows),default=0)
    words=[[True]*(emax+1) for _ in range(n)]
    for p,(e,mask) in rows:
        assert len(mask)==n and all(v & (1<<e) for v in mask)
        for i,k in enumerate(mask):
            words[i]=[b and bool(k & (1<<min(j,e))) for j,b in enumerate(words[i])]
    return txtset([any(w[i] for w in words) for i in range(emax+1)]),[txtset(w) for w in words]
def extract(d,r,records):
    two,three,loc,loc3=[parse_rows(t) for t in records]
    assert two[0][1]==three[0][1]==r['g']
    # Degrees and dimensions are certificate fields independent of polynomial digit size.
    assert len(two[0][5].strip('[]').split(','))==r['two']
    dims=[len(a.split(',')) if a!='[]' else 0 for a in three[0][5:7]]
    assert sum(dims)-1==r['three']
    assert loc[-1][0]==loc3[-1][0]=='witness'
    b3=literal_eval(loc3[0][2]); mw2=literal_eval(loc[-1][-1]); mw3=literal_eval(loc3[-1][-1])
    if r['G']!='[]':
        assert mw2 and mw3
        if r['group']=='known': assert len(mw2)==len(mw3)==1
    xy=[[v for v in l if v[0]=='p'] for l in (loc,loc3)]
    inspected=[int(z[1]) for z in xy[0]]
    assert inspected==[int(z[1]) for z in xy[1]]
    assert set(r['primes'])<=set(inspected)
    layers=[[(int(z[1]),literal_eval(z[-1])) for z in l if z[-1]!='[]'] for l in xy]
    s2,w2=projected(layers[0],2**r['two']-1)
    s3,w3=projected(layers[1],len(b3))
    def join(v):return ' '.join(map(str,v))
    def tight(rows):
        return join(p for p,(e,ms) in rows if any(v!=2**(e+1)-1 for v in ms))
    b=[max(valuation(e,l) for z in xy[0] for e in literal_eval(z[3])) for l in (2,3)]
    # Universal finite-prime tail forces the entire residue, including its prime-to-6 part, to O by choosing that cofactor separately.
    lower=2 if d in (181,199) else int(r['G']!='[]')
    line=dict(d=d,direction=1,field_polynomial=r['g'],rank_lower=lower,rank_upper_3=r['three'],rank_upper_2=r['two'],status='survives generator-free sieve',decisive_primes='',cohort=r['group'],old_decisive_primes=join(r['old']),probes=join(p for p,v in layers[0]),v2=s2,v3=s3,v2_by_word=';'.join(w2),v3_by_branch=';'.join(w3),trace_by_3_branch=loc3[0][3],v2_filter_primes=tight(layers[0]),v3_filter_primes=tight(layers[1]),archived_and_probe_primes=len(inspected),tail2_all_primes=b[0],tail3_all_primes=b[1])
    return line
def valuation(n,l):
    k=0
    while n%l==0:k+=1;n//=l
    return k
def table(path,rows,write):
    from io import StringIO
    out=StringIO(newline='')
    w=csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator='\n');w.writeheader();w.writerows(rows)
    if write:path.write_text(out.getvalue())
    else:assert path.read_text()==out.getvalue(),path
def rebuild(ds,workers):
    # Compare fresh arithmetic with saved output, then remove the witness and rerun the six local projections.
    original=jobs.STORE
    def fresh(dr):
        d,r=dr
        for phase in ('two','three','local','local3'):
            jobs.job(phase,d,r,125)
            data=json.loads(jobs.record(phase,d).read_text())
            ref=json.loads((original/phase/f'{d}.json').read_text())
            assert data['out']==ref['out'],(d,phase)
        if r['G']!='[]':
            for phase in ('local','local3'):
                p=jobs.record(phase,d)
                with_witness=parse_rows(json.loads(p.read_text()))
                p.rename(p.with_suffix('.audit'))
                jobs.job(phase,d,dict(r,G='[]'),125)
                bare=parse_rows(json.loads(p.read_text()))
                assert [(a[1],a[-1]) for a in bare if a[0]=='p']==[(a[1],a[-1]) for a in with_witness if a[0]=='p'],(d,phase,'point dependence')
    with tempfile.TemporaryDirectory(dir=ROOT) as where:
        jobs.STORE=Path(where)
        try:
            with concurrent.futures.ThreadPoolExecutor(workers) as pool:list(pool.map(fresh,ds))
        finally:jobs.STORE=original
def main():
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--fresh',action='store_true');p.add_argument('--ds',nargs='*',type=int);p.add_argument('--lo',type=int,default=0);p.add_argument('--hi',type=int,default=1000);p.add_argument('--workers',type=int,choices=[1,2],default=2)
    a=p.parse_args();rows=jobs.census();cert=[];timings=[]
    for d,r in rows.items():
        phases=('two','three','local','local3')
        rec=[json.loads(jobs.record(ph,d).read_text()) for ph in phases]
        assert all(z['ok'] for z in rec)
        cert.append(extract(d,r,rec));cost={ph:round(z['cpu'],6) for ph,z in zip(phases,rec)}
        timings.append(dict(d=d,cohort=r['group'],**cost,total=round(sum(cost.values()),6)))
    table(ROOT/'certificates.csv',cert,a.write);table(ROOT/'timings.csv',timings,a.write)
    assert Counter(z['cohort'] for z in cert)==dict(known=114,missing=36,rank2=12)
    if a.fresh:
        ds=[(d,r) for d,r in rows.items() if a.lo<=abs(d)<=a.hi and (not a.ds or d in a.ds)]
        rebuild(ds,a.workers);print('Fresh arithmetic and witness-free replay:',len(ds),'classes')
    print('Verified',len(cert),'certificate rows')
if __name__=='__main__':main()
