"""Incidences with other coefficient embeddings on the nine-distinct open set."""
from kummer_incidence import *
def conjugate_roots(f):
    n=f.poldegree()
    if n==2:return [P.Mod(x,f),P.Mod(-x-f.polcoef(1)/f.polcoef(2),f)]
    L=P.nfsplitting(P.polredabs(f))
    roots=list(P.nfroots(P.nfinit(L),f.subst(x,Z)))
    assert len(roots)==n
    return roots
def conjugate_bound(forms,d,f):
    fs=[P.Polrev(v,Z) for v in forms]
    roots=conjugate_roots(f);alpha=roots[0]
    polys=[P.Polrev([v.lift().subst(x,alpha) for v in row],Z) for row in forms]
    hs=[P(0) for _ in roots[1:]]
    for n in range(1,6):
        rel=implicit(fs,d,n);w=basis(polys,n)
        for i,b in enumerate(roots[1:]):
            if hs[i]==1:continue
            for col in rel:
                t=sum(k.lift().subst(x,b)*v for k,v in zip(col,w))
                if not t:continue
                hs[i]=saturate(P.gcd(hs[i],t),polys)
                if hs[i]==1:break
        if all(h==1 for h in hs):break
        if n>=3 and all(h!=0 for h in hs):break
    return hs,polys,alpha,roots
if __name__=='__main__':
    for info,f,A,Q,F,h in split_input():
        if len(P.polrootsreal(f))==f.poldegree():continue
        H,_,_,_=conjugate_bound(F,info[2],f)
        print('conjugate',*info,*(v.poldegree() for v in H),flush=True)
