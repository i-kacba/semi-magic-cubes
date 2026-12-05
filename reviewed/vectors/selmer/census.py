"""Assemble the forced-direction cohort and all archived prime rows."""
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
V = ROOT.parent
def csvrows(p):
    with p.open() as f:
        return list(csv.DictReader(f))

def census():
    cases = {}
    points = {int(r['d']): '['+r['x']+','+r['y']+']' for r in csvrows(V/'zerorow2/points.csv') if r['direction']=='1' and r['name']=='A'}
    pts0 = {int(a[0]): a[-1] for l in (V/'zerorow/witnesses.txt').read_text().splitlines() if (a:=l.split('|'))[1]=='1' and a[-1]!='[]'}
    sec = {int(r['d']):r for r in csvrows(V/'zerorow2/certificates.csv') if r['direction']=='1'}
    for r in csvrows(V/'zerorow/certificates.csv'):
        d=int(r['d'])
        if r['direction']!='1' or d in (68,117) or min(int(r[k]) for k in ('rank_upper_2','rank_upper_3'))==0: continue
        category='rank2' if d in (181,199) else 'known'
        G=points.get(d,pts0.get(d,'[]'))
        assert G!='[]'
        decisive=set(map(int,r['decisive_primes'].split()))
        for key in ('one_line_primes','paired_primes','rank_two_prime'):
            decisive.update(map(int,sec.get(d,{}).get(key,'').split()))
        cases[d]=dict(g=r['field_polynomial'],two=int(r['rank_upper_2']),three=int(r['rank_upper_3']),group=category,G=G,old=sorted(decisive),primes=set(decisive))
    for folder,logs in [('zerorow',['inert','other','maximal']),('zerorow2',['certificate-one','certificate-max','certificate-pair'])]:
        for log in logs:
            for l in (V/folder/(log+'.txt')).read_text().splitlines():
                a=l.split('|')
                if len(a)>3 and a[1]=='1' and int(a[0]) in cases: cases[int(a[0])]['primes'].add(int(a[2]))
    for r in csvrows(V/'pilot/direction-results.csv'):
        if r['a_E']!='1': continue
        group={'rank one expected but no point found':'missing','excluded by one-line sieve':'known','excluded by two-line sieve':'known','rank interval unresolved':'rank2'}.get(r['status'])
        if group is None: continue
        d=int(r['d'])
        decisive=list(map(int,r['decisive_primes'].split()))
        primes=set(decisive)
        for log in ['one_small','one','maximal','pair']:
            p=V/'pilot/jobs'/log/(str(d)+'.1.json')
            if p.exists():
                for l in json.loads(p.read_text())['stdout'].splitlines():
                    a=l.split('|')
                    if len(a)>3 and a[0]==str(d): primes.add(int(a[2]))
        cases[d]=dict(g=r['field_polynomial'],two=int(r['rank_upper_2']),three=int(r['rank_upper_3']),group=group,G=r['sieve_witness'] or r['exact_point'] or '[]',old=decisive,primes=primes)
    for r in cases.values(): r['primes']=sorted(r['primes'])
    return cases
