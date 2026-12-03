"""Actual F_7 components above each value orbit, including the grid stabilizer."""
from kummer_models import *
from cover_census import group,act,symmetric
def quotient(gens):
    piv={}
    def red(v):
        v=list(v)
        for i in sorted(piv):
            c=v[i];v=[(a-c*b)%3 for a,b in zip(v,piv[i])]
        return tuple(v)
    for v in gens:
        w=red(v)
        if any(w):
            i=next(i for i,t in enumerate(w) if t)
            piv[i]=tuple(t*pow(w[i],-1,3)%3 for t in w)
    return red,[i for i in range(9) if i not in piv]
def components(grid,p,d,k):
    assert p==7
    log={pow(3,i,7):i for i in range(6)}
    Q=[dictionary(p,d,k)[v] for v in grid];B=branch(p,k)
    exp=[u[0] for u in Q];C=[log[u[1]] for u in Q]
    red,free=quotient([(1,)*9]+list(zip(*exp)))
    if any(red(C)):return 0,0
    patterns={tuple(normalize(grid[j],p) for j in w):w for w in PERMS}
    actions=[]
    for g in group(p):
        moved=[act(symmetric(g,len(f)-1,p),f,p) for f in B]
        keys=[normalize(f,p) for f in B]
        match=[normalize(v,p) for v in moved]
        if set(keys)!=set(match):continue
        scales=[log[next(t for t in v if t)*pow(next(t for t in B[keys.index(b)] if t%p),-1,p)%p] for v,b in zip(moved,match)]
        M=symmetric(g,d,p);F=[act(M,v,p) for v in grid]
        perm=patterns.get(tuple(normalize(v,p) for v in F))
        if perm is None:continue
        sc=[next(t for t in v if t)*pow(next(t for t in grid[j] if t),-1,p)%p for v,j in zip(F,perm)]
        if len(set(sc))!=1:continue
        delta=[]
        for i,j in enumerate(perm):
            h=act(symmetric(g,len(Q[i][2])-1,p),Q[i][2],p)
            for u,t in zip(h,Q[j][2]):
                if t:
                    L=log[u*pow(t,-1,p)%p];break
            n=C[i]+sum(a*b for a,b in zip(exp[i],scales))+3*L-C[j]-log[sc[0]]
            assert n%6==0;delta.append(n//6%3)
        actions.append((perm,delta))
    pool=set()
    for c in product(range(3),repeat=len(free)):
        w=[0]*9
        for i,t in zip(free,c):w[i]=t
        pool.add(tuple(w))
    num=0
    while pool:
        a=pool.pop();num+=1
        for perm,delta in actions:
            w=[0]*9
            for i,j in enumerate(perm):w[j]=(a[i]+delta[i])%3
            pool.discard(red(w))
    return num,len(actions)
if __name__=='__main__':
    import sys
    for i,l in enumerate(open(sys.argv[1])):
        if not l.startswith('seed '):continue
        (p,d,k,m,t,s),g=parse_seed(l)
        if p==7:print(i,p,d,k,m,*components(g,p,d,k),s,flush=True)
