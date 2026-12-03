"""Exclude positive real values, including singular branches and nonreal embeddings."""
from kummer_conjugates import *
def exceptional_143(h,forms,f):
    w=P.varhigher('w',Z);positive_roots=[]
    for b in list(h.factor()[0]):
        counts=[]
        for F in forms:
            v=P.Mod(F,b)/P.Mod(forms[0],b)
            g=P.polresultant(b,w-v.lift(),Z)
            g=sum(t.lift()*w**i for i,t in enumerate(g.Vecrev()))
            g=P.polresultant(f,g,x)
            g=g/P.gcd(g,g.deriv(w))
            counts.append(int(P.polsturm(g,[0,P('oo')])))
        assert min(counts)==0
        positive_roots.append(counts.index(0))
    return positive_roots

if __name__=='__main__':
    for info,f,A,Q,F,h in split_input():
        i,p,d,k,m=info
        fs=[P.Polrev(v,Z) for v in F]
        if fs[0]+fs[4]+fs[8]==0:
            print(i,'zero magic sum');continue
        real=bool(len(P.polrootsreal(f)))
        if real:
            assert moving(fs,d)==1
            assert not any(real_signs(f,F,Q,h))
        if f.poldegree()>len(P.polrootsreal(f)):
            bounds,polys,_,_=conjugate_bound(F,d,f)
            for H in bounds:
                if H!=1:
                    assert i==143 and H.poldegree()==18
                    print(i,'exceptional ratios',exceptional_143(H,polys,f))
            v=[q[-1] for q in F]
            if all(v) and len({str(t) for t in v})==9:
                assert i==143
                assert (v[1]/v[0]).lift().poldegree()==1 and not real
        print(i,'distinct positive locus empty',flush=True)
