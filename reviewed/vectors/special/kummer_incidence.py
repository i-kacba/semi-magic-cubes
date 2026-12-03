"""Recover the source on the distinct-cell open and test conjugate intersections."""
from itertools import combinations_with_replacement
from kummer_images import *
def split_input():
    import sys
    seeds=open(sys.argv[1]).read().splitlines();deg={int(s.split()[0]):int(s.split()[-1]) for s in open(sys.argv[2])}
    for l in open(sys.argv[3]):
        if not l.startswith(('exact ','framed ')):continue
        i=int(l.split()[1])
        if deg[i]>1:continue
        yield load_model(l,seeds)

def saturate(h,F):
    if h==0:return h
    h=h/P.gcd(h,h.deriv(Z)) if h.poldegree()>0 else h
    for a in list(F)+[a-b for a,b in combinations(F,2)]:
        h=h/P.gcd(h,a)
        if h.poldegree()==0:return P(1)
    return h/h.pollead()

def basis(F,n):
    free=[F[i] for i in (0,1,2,3,6)]
    return [product_poly([free[i] for i in t]) for t in combinations_with_replacement(range(5),n)]
def product_poly(v):
    r=P(1)
    for t in v:r*=t
    return r
def moving(F,d):
    bound=P(0)
    for n in range(1,6):
        w=basis(F,n)
        cols=w+[Z*g for g in w]
        M=P.matrix(n*d+2,len(cols),[g.polcoef(j,Z) for j in range(n*d+2) for g in cols])
        for col in M.matker():
            b=sum(t*g for t,g in zip(w,list(col)[len(w):]))
            if b==0:continue
            bound=saturate(P.gcd(bound,b),F)
            if bound==1:return bound
        if bound!=0 and n>=3:return bound
    return bound
def implicit(F,d,n):
    w=basis(F,n)
    M=P.matrix(n*d+1,len(w),[g.polcoef(j,Z) for j in range(n*d+1) for g in w])
    return M.matker()

if __name__=='__main__':
    for info,f,A,Q,F,h in split_input():
        fs=[P.Polrev(v,Z) for v in F]
        H=moving(fs,info[2])
        print('inverse',*info,encode(f),H.poldegree(),str(H).replace(' ',''),flush=True)
