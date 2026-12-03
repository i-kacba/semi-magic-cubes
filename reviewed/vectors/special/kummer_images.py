"""Recover the actual value image of an imprimitive binary parametrization."""
from itertools import combinations
from kummer_real import *
Z=P.varhigher('T',x)
def lower(forms,d,m):
    fs=[P.Polrev(f,Z) for f in forms]
    members=[]
    for j in range(12):
        v=[f.subst(Z,j) for f in fs];u=next(i for i,t in enumerate(v) if t)
        g=P(0)
        for f,t in zip(fs,v):g=P.gcd(g,f*v[u]-t*fs[u])
        if g.poldegree()==m:members.append(g/g.pollead())
        if len(members)>=2 and members[0]!=members[-1]:break
    for a,b in combinations(members,2):
        if a==b:continue
        n=d//m
        cols=[a**i*b**(n-i) for i in range(n+1)]
        M=P.matrix(d+1,n+1,[v.polcoef(j,Z) for j in range(d+1) for v in cols])
        A=M.matindexrank()
        idx=list(map(int,A[0]))
        if len(idx)!=n+1:continue
        sub=P.matrix(n+1,n+1,[M[i-1,j] for i in idx for j in range(n+1)])
        C=sub**-1
        out=[]
        for f in fs:
            c=C*P.Col([f.polcoef(i-1,Z) for i in idx])
            if sum(t*v for v,t in zip(cols,c))!=f:break
            out.append(list(c))
        else:return out
    return None

if __name__=='__main__':
    import sys
    seeds=open(sys.argv[1]).read().splitlines();deg={int(s.split()[0]):int(s.split()[-1]) for s in open(sys.argv[2])}
    for l in open(sys.argv[3]):
        if not l.startswith('exact '):continue
        i=int(l.split()[1]);m=deg[i]
        if m==1:continue
        info,f,A,Q,F,h=load_model(l,seeds)
        low=lower(F,info[2],m)
        if low is None:print('unknown',i,flush=True);continue
        print('factor',i,info[2],m,'lower degree',info[2]//m,flush=True)
