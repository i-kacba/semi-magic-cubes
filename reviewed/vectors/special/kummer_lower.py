"""Identify all twelve imprimitive lifts by a lower census orbit."""
from kummer_images import *
from cover_census import group,act,symmetric
from kummer_lifts import grid_key
def low_mod(seed,p,d,m):
    fs=[[P.Mod(t,p) for t in v] for v in seed]
    L=lower(fs,d,m)
    if L is None:return None
    return [[int(t.lift()) for t in v] for v in L]
def ident(L,p,table):
    n=len(L[0])-1
    for g in group(p):
        C=symmetric(g,n,p)
        key=grid_key([act(C,v,p) for v in L],p)
        if key in table:return table[key]
    return None

if __name__=='__main__':
    import sys
    seeds=open(sys.argv[1]).read().splitlines();deg={int(s.split()[0]):int(s.split()[-1]) for s in open(sys.argv[2])}
    tables=defaultdict(dict)
    for i,l in enumerate(seeds):
        if not l.startswith('seed '):continue
        (p,d,k,m,t,s),g=parse_seed(l);tables[p,d][grid_key(g,p)]=i
    for l in open(sys.argv[3]):
        i=int(l.split()[1]);m=deg[i]
        if m==1:continue
        (p,d,k,r,t,s),g=parse_seed(seeds[i]);L=low_mod(g,p,d,m)
        j=ident(L,p,tables[p,d//m]) if L else None
        print(i,d,m,'image representative',j,flush=True)
