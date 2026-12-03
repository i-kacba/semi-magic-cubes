"""Recognize and exactly verify the factors of a rigid lift using PARI."""
from itertools import chain
from cypari2 import Pari
from kummer_models import *
P=Pari()
P.allocatemem(16<<20,192<<20,silent=True)
x=P('x')
def rational(t,N):
    v=reconstruct(t,N)
    if v and max(abs(v.numerator),v.denominator)>isqrt(isqrt(N)):return None
    return v

def data(Q,p,n,h=None):
    if h is None:N,h=digits(Q,p,n,True)
    else:N=p**n
    if h is None:return [],[],N
    scalars=[];flat=[];sizes=[]
    for (_,c,orig,L),v in zip(Q,h):
        j=next(j for j in reversed(range(len(orig))) if orig[j]%p)
        z=v[j]
        scalars.append(c*pow(z,3,N)%N)
        sizes.append(len(v))
        flat.extend(t*pow(z,-1,N)%N for t in v)
    return [s*pow(scalars[0],-1,N)%N for s in scalars]+flat,sizes,N

def recognize(vals,p,N,n):
    rats=[rational(t,N) for t in vals]
    unf=list(dict.fromkeys(t for t,r in zip(vals,rats) if r is None))
    if not unf:return P('x'),[P(str(v)) for v in rats]
    O=P(f'O({p}^{n})')
    cand=list(unf)
    cand.extend(sum((j+1)*t for j,t in enumerate(unf[:k]))%N for k in (3,7,30))
    tried=set()
    for k in (2,3,4,6,8,9,12):
        for v in dict.fromkeys(cand):
            f=P.algdep(O+v,k)
            if f.poldegree()!=k or max(abs(int(q)) for q in f.Vec())**(k+2)>isqrt(N) or not f.polisirreducible():continue
            g=P.polredabs(f)
            if str(g) in tried:continue
            tried.add(str(g))
            for a in P.polrootspadic(g,p,n):
                basis=[a**j for j in range(k)]
                r=P.Mod(x,g)
                conv={}
                for t in unf:
                    rel=list(map(int,P.lindep(basis+[O+t])))
                    if not rel[-1] or max(map(abs,rel))**(k+2)>isqrt(N):break
                    conv[t]=sum(-P(rel[j])*r**j for j in range(k))/rel[-1]
                else:return g,[conv[t] if v is None else P(str(v)) for t,v in zip(vals,rats)]
    return None,None

def factors(vals,sizes,Q):
    it=iter(vals[9:]);forms=[];hs=[]
    for c,l,q in zip(vals[:9],sizes,Q):
        h=[next(it) for _ in range(l)]
        hs.append(h)
        forms.append([c*x for x in mul(q[3],mul(h,mul(h,h)))])
    assert not list(it)
    return forms,hs

def encode(t):return str(t.lift()).replace(' ','')
def run(inputs,n):
    for i,stats,grid,h in inputs:
        p,d,k,m=stats
        Q=[dictionary(p,d,k)[f] for f in grid]
        vals,sizes,N=data(Q,p,n,h)
        if not vals:
            print('dies',i,*stats,N*p,flush=True);continue
        f,A=recognize(vals,p,N,n)
        if A is None:
            print('unknown',i,*stats,flush=True);continue
        forms,_=factors(A,sizes,Q)
        if any(rectangles(forms)):
            print('unverified',i,*stats,flush=True);continue
        print('exact',i,*stats,encode(f),*map(encode,A),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('seeds');parser.add_argument('--digits',default=90,type=int)
    args=parser.parse_args()
    def cases():
        for i,l in enumerate(open(args.seeds)):
            if not l.startswith('seed '):continue
            (p,d,k,m,t,s),grid=parse_seed(l)
            if (t,s)==(0,-1):yield i,(p,d,k,m),grid,None
    run(cases(),args.digits)
