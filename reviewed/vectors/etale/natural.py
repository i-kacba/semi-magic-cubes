"""Exact coefficient comparison in Z[S,a,b,c,d] and the generic Kummer rank."""
from itertools import combinations, permutations
from collections import Counter
from jets import matrix4

def plus(a,b):
    out=Counter(a)
    out.update(b)
    return {m:x for m,x in out.items() if x}

def scale(a,k):
    return {m:k*v for m,v in a.items() if k*v}

def mult(a,b):
    out=Counter()
    for i,x in a.items():
        for j,y in b.items():
            out[tuple(sorted(i+j))]+=x*y
    return {m:x for m,x in out.items() if x}

def heron(t):
    q={}
    for i,a in enumerate(t):
        q=plus(q,mult(a,a))
        for b in t[:i]:
            q=plus(q,scale(mult(a,b),-2))
    return q

def key(p):
    # Compare up to rational scalar.
    from fractions import Fraction
    lead=p[min(p)]
    return tuple((m,Fraction(x,lead)) for m,x in sorted(p.items()))

def scan():
    basis=[[int(i==j) for j in range(5)] for i in range(5)]
    cols=[matrix4(v[1:],v[0]) for v in basis]
    cells=[{(i,):c for i,c in enumerate(row) if c} for row in zip(*cols)]
    S={(0,):1}
    tri=Counter(key(heron([cells[i] for i in ix])) for ix in combinations(range(9),3))
    allten=Counter(key(heron(t)) for t in combinations(cells+[S],3))
    print('raw triples: 9 and 10 labels',len(tri),len(allten))
    polys=Counter()
    matches=[]
    for transpose in (False,True):
        ix=lambda i,j: j*3+i if transpose else i*3+j
        for i,k in combinations(range(3),2):
            for perm in permutations(range(3)):
                t=[mult(cells[ix(i,j)],cells[ix(k,perm[j])]) for j in range(3)]
                form=key(heron(t))
                polys[form]+=1
                if perm==(0,1,2):
                    matches.append(form)
    assert len(set(matches))==1
    print('matched and rematched pair quartics',len(polys),'multiplicities',sorted(polys.values()),'D occurs',polys[matches[0]])
    def rank3(rows):
        a=[[v%3 for v in row] for row in rows]
        r=0
        for i in range(6):
            k=next((k for k in range(r,len(a)) if a[k][i]),None)
            if k is None: continue
            a[r],a[k]=a[k],a[r]
            a[r]=[(v*pow(a[r][i],-1,3))%3 for v in a[r]]
            for j in range(r+1,len(a)):
                a[j]=[(v-a[j][i]*w)%3 for v,w in zip(a[j],a[r])]
            r+=1
        return r
    rel=[1,1,1,-1,-1,-1]
    q=lambda i,j:[int(k==i)-int(k==3+j) for k in range(6)]
    sub=lambda a,b:[e-f for e,f in zip(a,b)]
    z=[q(i,j) for i in range(3) for j in range(3)]
    m=[sub(q(0,perm[0]),q(1,perm[1])) for perm in permutations(range(3))]
    print('cells, ratios, line ranks',rank3([rel]+z)-1,rank3([rel]+[sub(v,z[0]) for v in z])-1,rank3([rel]+m)-1)
    assert all(rank3([rel,a,b])==3 for a,b in combinations(m,2))

if __name__=='__main__':
    scan()
