"""The three pilot fields with one certified bound and a failed opposite descent."""
import argparse,json,tempfile
from pathlib import Path
from ast import literal_eval
import jobs
from replay import parse_rows,projected,table
CASES=[(-814,'y^3 - 75*y - 102','three'),(-949,'y^3 - 75*y - 42','two'),(978,'y^3 + 69*y - 118','three')]
def run():
    output=[]
    for d,g,arm in CASES:
        r=dict(g=g,G='[]',primes=[])
        phase='local3' if arm=='three' else 'local'
        for ph in (arm,phase):jobs.job(ph,d,r,120)
        glob=jobs.raw(arm,d)[0].split('|')
        if arm=='three':assert sum(0 if s=='[]' else len(s.split(',')) for s in glob[5:7])==2
        else:assert glob[5]!='[]' and ',' not in glob[5]
        pairs=[(int(a[1]),literal_eval(a[-1])) for a in map(lambda s:s.split('|'),jobs.raw(phase,d)) if a[0]=='p']
        words=len(pairs[0][1][1]);s,w=projected(pairs,words)
        output.append(dict(d=d,direction=1,field_polynomial=g,rank_lower=0,rank_upper_3=1 if arm=='three' else '',rank_upper_2=1 if arm=='two' else '',status='survives generator-free sieve',decisive_primes='',probes=' '.join(str(p) for p,_ in pairs),v2=s if arm=='two' else 'uncomputed',v3=s if arm=='three' else 'uncomputed',by_word_or_branch=';'.join(w)))
    return output
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--fresh',action='store_true');a=p.parse_args()
    if a.fresh:
        with tempfile.TemporaryDirectory(dir=jobs.ROOT) as temp:
            jobs.STORE=Path(temp);rr=run()
    else:rr=run()
    table(jobs.ROOT/'one-sided.csv',rr,a.write);print('Verified',len(rr),'one-sided bounds')
