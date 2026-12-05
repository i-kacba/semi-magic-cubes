"""Replay both global descents, each decisive residue row, and all finite contradictions."""
from ast import literal_eval
import csv
from io import StringIO
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
def read(name): return (HERE/name).read_text()
def rows(name): return [r.split('|') for r in read(name).splitlines()]
def lskey(row): return tuple(map(int,row[:2]))
def vp(n,ell):
    v=0
    while n%ell==0: n//=ell; v+=1
    return v

def independent_check(core):
    """Enumerate finite representatives of every relevant integer valuation vector."""
    if any(not hs for p,g,hs in core): return
    import indices
    allprimes=[set().union(*(indices.factors(n).keys() for n in [g,*hs])) for p,g,hs in core]
    # A prime occurring only in one row can be assigned after choosing that row's order.
    primes=sorted(l for l in set.union(*allprimes) if sum(l in s for s in allprimes)>1)
    limits=[max(vp(n,l) for p,g,hs in core for n in [g,*hs]) for l in primes]
    def allowed(g,h,values):
        for l,v in zip(primes,values):
            a,b=vp(g,l),vp(h,l)
            if a and v<a-b or b and v>a-b: return False
        return True
    for v in product(*(range(-n,n+1) for n in limits)):
        assert not all(any(allowed(g,h,v) for h in hs) for _,g,hs in core),(core,v)

def run_gp(gp,*files):
    r=subprocess.run([gp,'-fq',*files],cwd=HERE,stdin=subprocess.DEVNULL,
                     capture_output=True,text=True,check=True)
    errors=[line for line in r.stderr.splitlines() if 'Warning:' not in line]
    assert not errors,errors
    return r.stdout

def main():
    gp=sys.argv[1]
    assert subprocess.check_output([sys.executable,'-B',str(HERE/'fields.py')],text=True)==read('input.gp')
    assert run_gp(gp,'input.gp','descent.gp','census.gp')==read('descent.txt')
    assert run_gp(gp,'input.gp','descent.gp','two.gp','twocensus.gp')==read('two.txt')
    threes,twos,points=map(rows,('descent.txt','two.txt','witnesses.txt'))
    assert len(threes)==len(twos)==len(points)==41
    assert subprocess.check_output([sys.executable,'-B',str(HERE/'indices.py')],text=True)==read('indices.txt')
    decisive={}
    for line in read('indices.txt').splitlines():
        if ' excluded ' in line:
            label,core=line.split(' excluded ')
            decisive[tuple(map(int,label.split()))]=literal_eval(core)
    sources={}
    for fname,func in [('inert.txt','probe'),('other.txt','other')]:
        for row in rows(fname):
            key=lskey(row),int(row[2])
            assert key not in sources
            sources[key]=func,'|'.join(row)
    checks=[]
    expect=[]
    table=StringIO()
    out=csv.writer(table,lineterminator='\n')
    out.writerow(['d','direction','field_polynomial','rank_lower','rank_upper_3','rank_upper_2','status','decisive_primes'])
    statuses={}
    for j,(a,b,c) in enumerate(zip(threes,twos,points),1):
        assert a[:3]==b[:3]==c[:3]
        key=lskey(a)
        P=c[-1]
        lower=int(P!='[]')
        upper3,upper2=int(a[7]),int(b[-1])
        assert min(upper3,upper2)>=lower
        if lower:
            checks.append(f'g=polredabs(data[{j}][3]);if(g!=({c[2]}),error("witness field"));')
            checks.append(f'K=nfinit(g);L=ellinit([0,0,1,0,-7],K);G=apply(z->Mod(z,g),{P});if(!ellisoncurve(L,G)||ellmul(L,G,18)==[0],error("witness point"));')
        core=decisive.get(key,[])
        primes=[p for p,_,_ in core]
        status='rank zero' if not min(upper3,upper2) else 'open'
        if core:
            assert lower==min(upper3,upper2)==1
            status='relative index'
            independent_check(core)
            for prime,order,hs in core:
                func,record=sources[key,prime]
                assert record.split('|')[-2:]==[str(order),str(hs)]
                checks.append(f'{func}(data[{j}],{P},{prime});')
                expect.append(record)
        if key==(-31,1):
            assert lower==min(upper3,upper2)==1 and not core
            func,record=sources[key,19]
            assert record.split('|')[-2:]==['42','[14, 42]']
            checks.append(f'{func}(data[{j}],{P},19);')
            expect.append(record)
            moduli={211:3,2179:42,2341:42}
            restrictions={}
            for record in read('maximal.txt').splitlines():
                r=record.split('|')
                assert lskey(r)==key
                p,ex,g,M=map(int,r[2:6])
                assert p not in restrictions and ex==g and g%M==0 and moduli[p]==M
                restrictions[p]=set(literal_eval(r[-1]))
                checks.append(f'maximal(data[{j}],{P},{p},{M});')
                expect.append(record)
            assert set(restrictions)==set(moduli)
            assert not any(i%2 and all(i%M in restrictions[p] for p,M in moduli.items())
                           for i in range(42))
            status='maximal exponent'
            primes=[19,*moduli]
        statuses.setdefault(key[0],[]).append(status)
        out.writerow([*key,a[2],lower,upper3,upper2,status,' '.join(map(str,primes))])
    with tempfile.NamedTemporaryFile(mode='w',suffix='.gp',dir=HERE) as f:
        f.write('\n'.join(checks+['quit','']));f.flush()
        result=run_gp(gp,'input.gp','inert.gp','log.gp','other.gp','maximal.gp',f.name)
    assert result.splitlines()==expect
    excluded=[d for d,ls in statuses.items() if 'open' not in ls]
    surviving=[d for d,ls in statuses.items() if 'open' in ls]
    assert len(statuses)==35 and len(excluded)==23 and len(surviving)==12
    assert statuses[68]==['rank zero','open','rank zero','open']
    assert statuses[117]==['relative index','relative index','rank zero','relative index']
    print('41 descent directions;',len(expect),'decisive prime rows reproduced.',file=sys.stderr)
    print('Excluded',excluded,'\nSurviving',surviving,file=sys.stderr)
    print(table.getvalue(),end='')

if __name__=='__main__': main()

