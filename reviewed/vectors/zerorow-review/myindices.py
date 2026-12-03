"""Referee check 3b: from the referee's own sieve rows (mysieve_rows.txt), decide by brute force over
all combinations of admissible orders whether the valuation constraints on s = n/m are contradictory."""
from ast import literal_eval
from itertools import product
from pathlib import Path
import csv
H=Path(__file__).resolve().parent
def fac(n):
    out={};p=2
    while p*p<=n:
        while n%p==0: out[p]=out.get(p,0)+1; n//=p
        p+=1
    if n>1: out[n]=1
    return out
rows={}
for r in (H/'mysieve_rows.txt').read_text().splitlines():
    a=r.split('|'); m=literal_eval(a[3]); rows.setdefault((int(a[0]),int(a[1])),{})[int(a[2])]=(m[2],m[3])
def consistent(choice):
    """choice: list of (g,h). Interval [lo,hi] for v_l(s) at each prime l."""
    lo={};hi={}
    for g,h in choice:
        a,b=fac(g),fac(h)
        for l in set(a)|set(b):
            x,y=a.get(l,0),b.get(l,0)
            if x: lo[l]=max(lo.get(l,-10**9),x-y)      # x,y>0: v=x-y ; y=0: v>=x
            if y: hi[l]=min(hi.get(l,10**9),x-y)       # x,y>0: v=x-y ; x=0: v<=-y
    return all(lo.get(l,-10**9)<=hi.get(l,10**9) for l in set(lo)|set(hi))
def contradictory(rs):
    if any(not hs for g,hs in rs): return True
    return not any(consistent(list(zip([g for g,_ in rs],hs))) for hs in product(*[hs for _,hs in rs]))
cert=list(csv.DictReader((H.parent/'zerorow'/'certificates.csv').open()))
print('--- decisive primes of certificates.csv, constraints recomputed from the referee rows')
for c in cert:
    if c['status']!='relative index': continue
    key=(int(c['d']),int(c['direction'])); ps=list(map(int,c['decisive_primes'].split()))
    rs=[rows[key][p] for p in ps]
    print(key,ps,[(g,hs) for g,hs in rs],'CONTRADICTORY' if contradictory(rs) else 'NOT contradictory')
print('--- all computed rows per direction (every prime of inert.txt/other.txt)')
for key in sorted(rows):
    rs=list(rows[key].values())
    # full product can be large: prune row by row
    states=[[]]
    for g,hs in rs:
        states=[st+[(g,h)] for st in states for h in hs if consistent(st+[(g,h)])]
        # keep only distinct constraint signatures to bound growth
        seen={};
        for st in states:
            lo={};hi={}
            for gg,h in st:
                a,b=fac(gg),fac(h)
                for l in set(a)|set(b):
                    x,y=a.get(l,0),b.get(l,0)
                    if x: lo[l]=max(lo.get(l,-10**9),x-y)
                    if y: hi[l]=min(hi.get(l,10**9),x-y)
            seen[(tuple(sorted(lo.items())),tuple(sorted(hi.items())))]=st
        states=list(seen.values())
        if not states: break
    print(key,'excluded' if not states else 'open',len(rs),'primes')
