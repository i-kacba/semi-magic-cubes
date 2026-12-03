"""One cubic covering in every orbit of the section 20 conic over F_11."""
import argparse
from itertools import product
from cover_census import BASES, act, group, inverse, normalize, stabilizer, symmetric
from good_lifts import model, lift_model
from collapsed_product import lin,mul

P=11
M=3


def coprime(a,b):
    if not (a[-1] or b[-1]):
        return False
    a,b=list(a),list(b)
    def trim(v):
        while v and v[-1]==0:v.pop()
    trim(a);trim(b)
    while b:
        while len(a)>=len(b):
            k=len(a)-len(b)
            c=a[-1]*pow(b[-1],-1,P)%P
            for i,t in enumerate(b):a[k+i]=(a[k+i]-c*t)%P
            trim(a)
        a,b=b,a
    return len(a)==1


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--representatives",action="store_true",help="print numerator and denominator coefficients for every orbit")
    args=parser.parse_args()
    G=group(P)
    transforms={g:symmetric(g,M,P) for g in G}
    polys=list(product(range(P),repeat=4))
    denoms={normalize(v,P) for v in polys if any(v)}
    charts={}
    pool=set()
    source_rep={}
    while denoms:
        d=min(denoms)
        stabil=[]
        for g in G:
            h=act(transforms[g],d,P)
            norm=normalize(h,P)
            charts.setdefault(norm,transforms[inverse(g,P)])
            denoms.discard(norm)
            if norm==d:
                scale=pow(next(t for t in h if t),-1,P)
                stabil.append((transforms[g],scale))
        for n in polys:
            if (n,d) in source_rep or not coprime(n,d):
                continue
            pool.add((n,d))
            for T,k in stabil:
                nn=tuple(k*t%P for t in act(T,n,P))
                source_rep[nn,d]=(n,d)
    def canonical(n,d):
        k=pow(next(t for t in d if t),-1,P)
        d=tuple(k*t%P for t in d);n=tuple(k*t%P for t in n)
        T=charts[d]
        h=act(T,d,P);l=pow(next(t for t in h if t),-1,P)
        return source_rep[tuple(l*t%P for t in act(T,n,P)),tuple(l*t%P for t in h)]
    base=[[n//P**k%P for k in range(3)] for n in BASES[(P,2)][0]]
    target=stabilizer(base,G,P)
    checked=0
    while pool:
        n,d=pool.pop()
        for a,b,c,e in target:
            nn=[(a*x+b*y)%P for x,y in zip(n,d)]
            dd=[(c*x+e*y)%P for x,y in zip(n,d)]
            pool.discard(canonical(nn,dd))
        n2,nd,d2=mul(n,n),mul(n,d),mul(d,d)
        grid=[[t%P for t in lin((a,d2),(b,nd),(c,n2))] for a,b,c in base]
        label,rows,sqrt3=model(P,grid,3)
        lift_model(label,rows,sqrt3,P)
        if args.representatives:
            print("cover",*n,"/",*d)
        checked+=1
    assert checked==2514
    print('Algebraic models verified modulo 11^8 for all',checked,'cubic-cover orbits.')


if __name__=='__main__':main()
