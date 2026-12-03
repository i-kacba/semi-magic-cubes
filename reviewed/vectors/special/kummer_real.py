"""Archimedean sign intervals and generic image degrees of reconstructed models."""
from kummer_fields import *
from fractions import Fraction
from itertools import combinations
def load_model(line,seeds):
    tag,i,p,d,k,m,poly,*vals=line.split()
    i,p,d,k,m=map(int,(i,p,d,k,m))
    stats,grid=parse_seed(seeds[i])
    assert stats[:4]==(p,d,k,m)
    Q=[dictionary(p,d,k)[f] for f in grid]
    f=P(poly)
    A=[P.Mod(P(a),f) if f.poldegree()>1 else P(a) for a in vals]
    if tag=='framed':
        H,A=A[:4],A[4:]
        new=[]
        for e,c,u,L in Q:
            L=[1]
            for _ in range(e[0]):L=mul(L,H)
            new.append((e,c,u,L))
        Q=new
    F,h=factors(A,[len(q[2]) for q in Q],Q)
    assert not any(rectangles(F))
    return (i,p,d,k,m),f,A,Q,F,h

def real_signs(f,forms,Q,h):
    z=P('z');x=P('x')
    # A primitive integer polynomial whose roots contain all real sign changes
    # in every embedding. PARI supplies real-root isolations at dyadic cuts.
    polys=[sum(P(g).lift()*z**i for i,g in enumerate(v)) for v in h]
    polys.extend(sum(P(g).lift()*z**i for i,g in enumerate(q[3])) for q in Q)
    norms=[P.polresultant(f,q,x) for q in polys]
    R=P(1)
    for u in norms:R=P.lcm(R,u)
    R=R/P.gcd(R,R.deriv(z));R=R/R.pollead()
    isol=list(P.polrootsreal(R)); cuts=[]
    if not len(isol):cuts=[0]
    else:
        cuts.append(int(P.floor(isol[0]))-1)
        for l,r in zip(isol,list(isol)[1:]):
            scale=1
            while int(P.floor(l*scale))+1>=int(P.ceil(r*scale)):scale*=2
            cuts.append(P(int(P.floor(l*scale))+1)/scale)
        cuts.append(int(P.ceil(isol[-1]))+1)
    assert all(R.subst(z,t)!=0 for t in cuts)
    b=[-P('oo')]+cuts+[P('oo')]
    counts=[int(P.polsturm(R,[a,b])) for a,b in zip(b,b[1:])]
    assert counts==[0]+[1]*len(isol)+[0]
    roots=list(P.polrootsreal(f));out=[[] for root in roots]
    if not roots:return out
    if f.poldegree()>1:
        g,a=P.polredabs(f,1)
        nf=P.nfinit(g)
    for t in cuts:
        v=[sum(q*t**j for j,q in enumerate(col)) for col in forms]
        signs=[list(P.nfeltsign(nf,w.lift().subst(x,a))) if f.poldegree()>1 else [int(w>0)] for w in v]
        for j,sig in enumerate(zip(*signs)):
            if len(set(sig))==1:out[j].append(str(t))
    return out

if __name__=='__main__':
    import sys
    seeds=open(sys.argv[1]).read().splitlines()
    for l in open(sys.argv[2]):
        if not l.startswith(('exact ','framed ')):continue
        info,f,A,Q,F,h=load_model(l,seeds)
        print(*info,'field',P.polredabs(f),'real positions',real_signs(f,F,Q,h),flush=True)
