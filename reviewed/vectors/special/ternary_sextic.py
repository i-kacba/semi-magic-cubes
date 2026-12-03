"""Good ternary sextic profiles after the triangular and product conditions."""
from collections import Counter
from itertools import combinations, product
from math import comb
from collapsed_product import mul, lin, red


def remainder(a,b):
    b=list(b)
    while b and not b[-1]:b.pop()
    a=list(a)
    for i in range(len(a)-1,len(b)-2,-1):
        v=a[i]*pow(b[-1],-1,3)
        for j,c in enumerate(reversed(b)):a[i-j]=(a[i-j]-v*c)%3
    return tuple(a[:len(b)-1])


def coprime(a,b):
    if not a[-1] and not b[-1]:return False
    while any(b):
        a,b=b,remainder(a,b)
    return not any(a[1:])


def section_divides(a,b):
    top=max(i for i,v in enumerate(a) if v)
    return not any(remainder(b,a)) and not any(b[len(b)-(len(a)-1-top):])


def run():
    cubics=list(product(range(3),repeat=4))[1:]
    pairs={tuple(sorted((a,b))) for a,b in combinations(cubics,2) if coprime(a,b)}
    def change(q,M):
        a,b,c,d=M
        out=[0]*4
        for i,k in enumerate(q):
            for j in range(i+1):
                for l in range(4-i):
                    out[j+l]+=k*comb(i,j)*a**j*b**(i-j)*comb(3-i,l)*c**l*d**(3-i-l)
        return tuple(v%3 for v in out)
    matrices=[m for m in product(range(3),repeat=4) if (m[0]*m[3]-m[1]*m[2])%3]
    tables=[{q:change(q,m) for q in cubics} for m in matrices]
    seen=set()
    counts=Counter()
    for qs in combinations(cubics,3):
        if qs in seen or any(pair not in pairs for pair in combinations(qs,2)):continue
        seen.update(tuple(sorted(table[q] for q in qs)) for table in tables)
        counts['triangles']+=1
        f,g,h=qs
        a=[mul(f,g),mul(f,h),mul(g,h)]
        v=[mul(q,q) for q in (h,g,f)]
        av2=[mul(x,mul(y,y)) for x,y in zip(a,v)]
        v3=[mul(y,mul(y,y)) for y in v]
        for beta in range(3):
            y=[red(lin((1,u),(beta,w)),3) for u,w in zip(av2,v3)]
            if not all(section_divides(red(mul(q,q),3),red(lin((1,y[i]),(-1,y[j])),3))
                       for q,i,j in ((f,0,1),(g,0,2),(h,1,2))):continue
            counts['second-order (triangle,beta)']+=1
    print('ternary good sextic census',counts)
    assert counts=={'triangles':509}


if __name__=='__main__':run()
