"""Count all maps to each lower-degree image, modulo source and grid symmetries."""
from collections import Counter
from itertools import permutations, product
from math import comb
from collapsed_product import mul, rref
from good_lifts import rectangles, model

# Reduced image representatives printed by good_prime.cpp. Digits run in ascending powers of x.
BASES = {
    (11, 2): [(122,255,1169,790,1121,512,975,884,327)],
    (5, 4): [(27,788,1168,1278,2691,3061,1900,1794,1414)],
    (11, 4): [(1397,41403,62551,80436,24103,110392,95443,81401,50564),
              (1397,41403,105386,80436,24103,122675,95443,81401,65377)],
}


def normalize(v,p):
    c=next(x for x in v if x%p)
    return tuple(x*pow(c,-1,p)%p for x in v)


def group(p):
    return [g for g in product(range(p),repeat=4)
            if (g[0]*g[3]-g[1]*g[2])%p and next(x for x in g if x)==1]


def compose(g,h,p):
    a,b,c,d=g; x,y,z,t=h
    return normalize((a*x+b*z,a*y+b*t,c*x+d*z,c*y+d*t),p)


def inverse(g,p):
    a,b,c,d=g
    return normalize((d,-b,-c,a),p)


def classes(G,p):
    left=set(G)
    result=[]
    while left:
        g=min(left)
        C={compose(compose(h,g,p),inverse(h,p),p) for h in G}
        result.append((g,C))
        left-=C
    return result


def symmetric(g,m,p):
    """Columns of substitution on degree-m forms with coefficients in ascending order."""
    a,b,c,d=g
    return [[sum(comb(j,k)*comb(m-j,i-k)*a**k*b**(j-k)*c**(i-k)*d**(m-j-i+k)
                 for k in range(max(0,i-m+j),min(i,j)+1))%p
             for i in range(m+1)] for j in range(m+1)]


def act(columns,v,p):
    return [sum(x*y for x,y in zip(row,v))%p for row in zip(*columns)]


def stabilizer(forms,G,p):
    permuted=set()
    for r in permutations(range(3)):
        for c in permutations(range(3)):
            for tr in (False,True):
                permuted.add(normalize(sum((forms[3*j+i if tr else 3*i+j] for i in r for j in c),[]),p))
    stabil=[]
    for g in G:
        M=symmetric(g,len(forms[0])-1,p)
        if normalize(sum((act(M,v,p) for v in forms),[]),p) in permuted:
            stabil.append(g)
    return stabil


def eigenlines(cols,p):
    n=len(cols)
    total=0
    for scalar in range(1,p):
        eq=[[x-scalar*(i==j) for i,x in enumerate(col)] for j,col in enumerate(cols)]
        nullity=len(rref(eq,[0]*n,p)[1])
        total+=(p**nullity-1)//(p-1)
    return total


def orbit_counts(G,cl,stabil,max_degree,p,weights=None):
    total=Counter()
    for g,C in cl:
        sym=[symmetric(g,m,p) for m in range(max_degree+1)]
        divisors=[eigenlines(M,p) for M in sym]
        for t,T in cl:
            weight=sum((weights[h] if weights else 1) for h in set(stabil)&T)
            if not weight:
                continue
            a,b,c,d=t
            free=[]
            for m,M in enumerate(sym):
                # Projective fixed points of t composed with precomposition by g.
                cols=[[v*x%p for v in factors for x in col]
                      for factors in [(a,c),(b,d)] for col in M]
                count=eigenlines(cols,p)-sum(divisors[m-k]*free[k] for k in range(m))
                free.append(count)
                total[m]+=len(C)*weight*count
    order=len(G)*len(stabil)
    assert all(n%order==0 for n in total.values())
    return {m:n//order for m,n in total.items()}


def jacobian(forms,p):
    e=len(forms[0])-1
    cols=[]
    for j,q in enumerate(forms):
        square=mul(q,q)
        for k in range(e+1):
            t=[[0]*(3*e+1) for _ in forms]
            t[j][k:k+len(square)]=[3*x for x in square]
            cols.append(rectangles(t))
    return len(cols)-len(rref(cols,[0]*(4*(3*e+1)),p)[1])


def main():
    for p in (5,11):
        G=group(p)
        cl=classes(G,p)
        for (prime,e),seeds in BASES.items():
            if prime!=p:
                continue
            for ids in seeds:
                forms=[[v//p**k%p for k in range(e+1)] for v in ids]
                name=model(p,forms,3 if e==2 else 5)[0]
                if e==2:
                    name='plane conic'
                stabil=stabilizer(forms,G,p)
                counts=orbit_counts(G,cl,stabil,8//e,p)
                rank=jacobian(forms,p)
                assert rank==(23 if e==2 else 40)
                assert counts[1]==1
                if e==2:
                    assert counts[2]==42
                print('p',p,'image',name,'Jacobian',rank,'target stabilizer',len(stabil),
                      'degree of cover -> orbits',counts)


if __name__=='__main__':
    main()
