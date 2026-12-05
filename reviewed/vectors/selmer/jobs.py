"""Independent, bounded single-thread GP jobs with atomic resume records."""
import argparse
import concurrent.futures
import json
import os
import subprocess
import tempfile
import time
from pathlib import Path
ROOT = Path(__file__).resolve().parent
STORE = Path(os.environ.get("SELMER_JOBS", ROOT/"jobs"))
def census():
    return {int(d):r for d,r in json.loads((ROOT/"cases.json").read_text()).items()}
GP=os.environ.get('GP','gp')
PROBES=[7,13,19,31,37,43]
def record(phase,d):
    return STORE/phase/(str(d)+'.json')
def raw(phase,d):
    return json.loads(record(phase,d).read_text())['out'].splitlines()
def job(phase,d,r,timeout):
    path=record(phase,d)
    if path.exists(): return
    path.parent.mkdir(parents=True,exist_ok=True)
    head='default(nbthreads,1);default(parisizemax,"480M");setrand(67123);\n'
    if phase in ('two','three'):
        files=['descent.gp']+(['two.gp'] if phase=='two' else [])
        body=('tworun' if phase=='two' else 'run')+f'([{d},1,{r["g"]}]);'
    else:
        files=['local.gp']+(['three-local.gp'] if phase=='local3' else [])
        definitions=[]
        if record('two',d).exists():
            v=raw('two',d)[0].split('|')
            definitions.append(f'g={v[1]};M=nfinit({v[2]});base=Mod({v[3]},M.pol);th=Mod({v[4]},M.pol);sg={v[5]};')
        if record('three',d).exists():
            v=raw('three',d)[0].split('|')
            definitions.append(f'g={v[1]};U=nfinit({v[2]});b3=Mod({v[3]},U.pol);w3=Mod({v[4]},U.pol);sp={v[5]};sm={v[6]};')
        function='go3' if phase=='local3' else 'go'
        definitions.append(f'{function}({d},{r["G"]},{sorted(set(PROBES+r["primes"]))},{PROBES});')
        body='\n'.join(definitions)
    with tempfile.NamedTemporaryFile(mode='w',suffix='.gp',dir=ROOT) as f, tempfile.TemporaryFile(dir=ROOT) as out, tempfile.TemporaryFile(dir=ROOT) as err:
        f.write(head+body+'\nprint("DONE");\nquit\n');f.flush()
        t=time.monotonic()
        p=subprocess.Popen([GP,'-fq',*files,f.name],cwd=ROOT,stdin=subprocess.DEVNULL,stdout=out,stderr=err)
        while True:
            pid,status,usage=os.wait4(p.pid,os.WNOHANG)
            if pid: break
            if time.monotonic()-t>timeout:
                p.kill()
                _,status,usage=os.wait4(p.pid,0)
                break
            time.sleep(.05)
        p.returncode=os.waitstatus_to_exitcode(status)
        out.seek(0);err.seek(0)
        s=out.read().decode().strip();e=err.read().decode().strip()
        good=s.endswith('DONE') and p.returncode==0 and all('Warning:' in l for l in e.splitlines())
        dat=dict(out=s.removesuffix('DONE').strip(),err=e,cpu=usage.ru_utime+usage.ru_stime,wall=time.monotonic()-t,ok=good)
    dest=path if good else path.with_suffix('.error')
    tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(dat)+'\n');tmp.replace(dest)
    if not good: print(phase,d,e[-500:],flush=True)
def main():
    a=argparse.ArgumentParser()
    a.add_argument('phase',choices=['two','three','local','local3']);a.add_argument('--ds',nargs='*',type=int);a.add_argument('--group');a.add_argument('--workers',type=int,choices=[1,2],default=2);a.add_argument('--timeout',type=int,default=125);a.add_argument('--lo',type=int,default=0);a.add_argument('--hi',type=int,default=1000)
    args=a.parse_args();rows=census()
    ds=[d for d,r in rows.items() if args.lo<=abs(d)<=args.hi and (not args.ds or d in args.ds) and (not args.group or r['group']==args.group)]
    with concurrent.futures.ThreadPoolExecutor(args.workers) as pool:
        list(pool.map(lambda d:job(args.phase,d,rows[d],args.timeout),ds))
if __name__=='__main__': main()
