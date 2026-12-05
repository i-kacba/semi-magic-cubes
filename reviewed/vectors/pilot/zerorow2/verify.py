"""Replay the exact arithmetic certificates. Run from any directory with the supplied gp."""
import csv
import json
from itertools import product
from math import gcd
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
OLD=ROOT.parent/'zerorow'
GP=sys.argv[1]
record='--record' in sys.argv
def readcsv(path):
    with path.open() as f:return list(csv.DictReader(f))

def gp(files,body=None):
    if body is not None:
        with tempfile.NamedTemporaryFile(mode='w',suffix='.gp',dir=ROOT) as f:
            f.write('\n'.join(body+['quit'])+'\n');f.flush()
            return gp([*files,f.name])
    p=subprocess.run([GP,'-fq',*map(str,files)],cwd=ROOT,stdin=subprocess.DEVNULL,capture_output=True,text=True,check=True)
    bad=[line for line in p.stderr.splitlines() if 'Warning:' not in line]
    if bad:raise RuntimeError('\n'.join(bad))
    return p.stdout

def certificate(name,output):
    if record:(ROOT/name).write_text(output)
    assert (ROOT/name).read_text()==output,name

def factors(x):
    out={}
    for q in range(2,x+1):
        if q*q>x:break
        while x%q==0:out[q]=1+out.get(q,0);x//=q
    if x>1:out[x]=1
    return out

def order_impossible(rows):
    if any(not hs for p,g,hs in rows):return True
    primes=sorted(set().union(*(set(factors(n)) for p,g,hs in rows for n in [g,*hs])))
    vals=lambda x,q:factors(x).get(q,0)
    lim=[max(vals(n,q) for p,g,hs in rows for n in [g,*hs]) for q in primes]
    for v in product(*(range(-m,m+1) for m in lim)):
        if all(any(all((not (a:=vals(g,q)) or s>=a-vals(h,q)) and
                       (not (b:=vals(h,q)) or s<=vals(g,q)-b)
                       for s,q in zip(v,primes)) for h in hs) for p,g,hs in rows):return False
    return True

def quotient(pair,m):
    return tuple(sorted(min(a%m,(-a)%m) for a in pair))

old=readcsv(OLD/'certificates.csv')
lookup={(int(r['d']),int(r['direction'])):(i,r) for i,r in enumerate(old,1)}
points={}
for r in readcsv(ROOT/'points.csv'):
    key=int(r['d']),int(r['direction'])
    assert r['field']==lookup[key][1]['field_polynomial']
    points[key,r['name']]='['+r['x']+','+r['y']+']'
table=readcsv(ROOT/'certificates.csv')
assert len({r['d'] for r in table})==12
assert len({r['d'] for r in table if r['class_status']=='EXCLUDED'})==9
base=['../zerorow/input.gp','inert.gp','other.gp','log.gp','maximal.gp','pair.gp','ind.gp','rank2res.gp','sat2.gp','logrank.gp']
groups={key:[] for key in ['one','pair','max','rank2','ind','sat2','logrank']}
checks=['checkpoint(g,P)={my(K=nfinit(g),E=ellinit([0,0,1,0,-7],K),W=apply(z->Mod(z,g),P));if(!ellisoncurve(E,W)||ellmul(E,W,18)==[0],error("bad witness"));};']
for r in table:
    key=d,k=int(r['d']),int(r['direction'])
    i,oldr=lookup[key];n=int(r['fermat_rank'])
    assert n==min(int(oldr[z]) for z in ('rank_upper_3','rank_upper_2'))
    if n==0:continue
    A=points[key,'A'];g=oldr['field_polynomial'];row=f'data[{i}]'
    checks.append(f'checkpoint({g},{A});')
    if n==2:
        B=points[key,'B'];checks.append(f'checkpoint({g},{B});')
        groups['ind'].append(f'ind({d},{g},{A},{B},2);')
        groups['sat2'].append(f'sat2({d},{g},{A},{B});')
        groups['logrank'].append(f'logrank({d},{g},{A},{B},7);')
        groups['rank2'].append(f'res2({d},{g},{A},{B},{r["rank_two_prime"]});')
    for p in map(int,r['one_line_primes'].split()):
        groups['one'].append(f'if(polisirreducible(Mod(1,{p})*({g})),probe({row},{A},{p}),other({row},{A},{p}));')
    for p in map(int,r['paired_primes'].split()):
        groups['pair'].append(f'pairrow({row},{A},{p});')
        m=39 if d==-182 else 3
        groups['max'].append(f'maximal({row},{A},{p},{m});')
assert gp(base,checks)==''

out={k:gp(base,cmd) for k,cmd in groups.items()}
for k,s in out.items():certificate('certificate-'+k+'.txt',s)
assert 'enlarge' not in out['sat2']
assert all(line.split('|')[2]=='2' for line in out['logrank'].splitlines())
for fn, jobs in [('cubepoints','coverjobs.gp'),('lastpoint','last.gp')]:
    certificate(fn+'.txt',gp(['../zerorow/input.gp','cubepoints.gp',jobs]))
    for row in (ROOT/(fn+'.txt')).read_text().splitlines():
        _,d,k,_,P=row.split('|');assert P.replace(' ','')==points[(int(d),int(k)),'A'].replace(' ','')
assert len(out['ind'].splitlines())==3
for line in out['ind'].splitlines():
    tests=json.loads(line.split('|')[-1])
    assert len(tests)==3 and all(isinstance(z,list) and len(z)==3 for z in tests)

orders={}
for line in out['one'].splitlines():
    a=line.split('|');orders.setdefault(int(a[0]),[]).append((int(a[2]),int(a[-2]),json.loads(a[-1])))
assert set(orders)=={-157,-109,173,182}
for R in orders.values():assert order_impossible(R)
paired={}
for line in out['pair'].splitlines():
    a=line.split('|');paired.setdefault(int(a[0]),[]).append((int(a[3]),json.loads(a[-1])))
assert set(paired)=={-182,-157,-109,-107,-23,33,68,96,173,182}
for d,R in paired.items():
    if len(R)==1:assert R[0][1]==[]
    else:
        assert d==-182 and len(R)==2
        m=gcd(R[0][0],R[1][0])
        assert m==39 and not ({quotient(z,m) for z in R[0][1]} & {quotient(z,m) for z in R[1][1]})

for fn in ['jacobian','genus','disks']:
    certificate(fn+'.txt',gp([fn+'.gp']))
assert all(f'upper|{d}|1|0|1' in (ROOT/'jacobian.txt').read_text() for d in (-23,-107,96))
assert '-23|5|[3]|' in (ROOT/'disks.txt').read_text() and '-107|5|[2]|' in (ROOT/'disks.txt').read_text()
assert '96|37|[9, 12, 16]|' in (ROOT/'disks.txt').read_text()
assert (ROOT/'tangent.txt').read_text()==subprocess.check_output([sys.executable,'-B',str(ROOT/'tangent.py')],text=True)
certificate('pairfields.txt',gp(['../lines/inputs.gp','pairfields.gp']))
assert gp(['../zerorow/full.gp'])==(OLD/'numberfields.txt').read_text()
assert gp(['../zerorow/completion.gp'])==(OLD/'completion.txt').read_text()
certificate('controls.txt',gp(['../lines/inputs.gp',*base[1:6],'controls.gp']))
certificate('oldcontrols.txt',gp(['../lines/inputs.gp',*base[1:5],'../zerorow/controls.gp']))
assert (ROOT/'shared.txt').read_text()==subprocess.check_output([sys.executable,'-B',str(OLD/'shared.py')],text=True)
print('Verified nine class exclusions, the conditional direction-2 obstruction at 68, 16 points, three rank-two bases, three genus-two descents, and the control calculations.')
