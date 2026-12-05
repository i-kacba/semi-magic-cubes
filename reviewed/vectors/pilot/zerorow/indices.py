"""Intersect unbounded relative-index valuation constraints from the inert reductions."""
from ast import literal_eval
from collections import defaultdict
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
def factors(n):
    out = {}
    p = 2
    while p*p <= n:
        while n%p == 0:
            out[p] = out.get(p,0)+1
            n //= p
        p += 1
    if n > 1: out[n] = 1
    return out

def options(rows):
    # A Cartesian product of integer intervals. None denotes the corresponding infinity.
    states = {()}
    for p,g,possible in rows:
        nxt = set()
        for h in possible:
            a,b = factors(g),factors(h)
            for state in states:
                bounds = {prime:(lo,hi) for prime,lo,hi in state}
                for prime in a.keys()|b.keys():
                    x,y = a.get(prime,0),b.get(prime,0)
                    lo,hi = bounds.get(prime,(None,None))
                    if x: lo=x-y if lo is None else max(lo,x-y)
                    if y: hi=x-y if hi is None else min(hi,x-y)
                    if lo is not None and hi is not None and lo>hi: break
                    bounds[prime]=lo,hi
                else: nxt.add(tuple((k,*bounds[k]) for k in sorted(bounds)))
        states=nxt
        if not states:return False
    return bool(states)

def main():
    fields=defaultdict(list)
    for line in ((HERE/'inert.txt').read_text()+(HERE/'other.txt').read_text()).splitlines():
        d,i,p,_,_,_,g,hs=line.split('|')
        fields[int(d),int(i)].append((int(p),int(g),literal_eval(hs)))
    for key,rows in sorted(fields.items()):
        if options(rows): print(*key,'open'); continue
        core=rows[:]
        for row in rows:
            test=[v for v in core if v!=row]
            if not options(test): core=test
        print(*key,'excluded',core)

if __name__=='__main__': main()
