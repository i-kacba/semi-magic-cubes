# Referee check 2b: brute force of the valuation rules for the one-line rows (own code).
# Row = (p, g, [possible h]).  For each prime l:  g_l,h_l>0 -> v_l(s)=g_l-h_l ;  only g_l>0 -> v_l(s)>=g_l ;
# only h_l>0 -> v_l(s)<=-h_l ;  neither -> free.  A class is excluded iff no choice of one h per row is consistent.
from itertools import product
def val(n,l):
    k=0
    while n%l==0: n//=l; k+=1
    return k
def primes(n):
    out=set(); q=2
    while q*q<=n:
        while n%q==0: out.add(q); n//=q
        q+=1
    if n>1: out.add(n)
    return out
def consistent(rows):
    ls=set()
    for p,g,hs in rows:
        ls|=primes(g)
        for h in hs: ls|=primes(h)
    for choice in product(*[hs for p,g,hs in rows]):
        ok=True
        for l in ls:
            lo,hi=-10**9,10**9
            for (p,g,hs),h in zip(rows,choice):
                a,b=val(g,l),val(h,l)
                if a and b: lo=max(lo,a-b); hi=min(hi,a-b)
                elif a: lo=max(lo,a)
                elif b: hi=min(hi,-b)
            if lo>hi: ok=False; break
        if ok: return choice
    return None
rows={-157:[(13,42,[])],-109:[(67,21,[])],173:[(43,741,[1,247]),(67,21,[19,266])],182:[(19,21,[1,14]),(31,84,[2,14,28]),(61,60,[1,20])]}
for d,R in rows.items():
    c=consistent(R)
    print(d,'rows',R,'->','EXCLUDED (no consistent choice)' if c is None else 'consistent choice %s'%(c,))
# each row of 173 and of 182 alone, and each pair for 182, is consistent (so all listed primes are needed)
for d in (173,182):
    R=rows[d]
    for i in range(len(R)):
        S=R[:i]+R[i+1:]
        print(d,'without prime',R[i][0],'->','excluded' if consistent(S) is None else 'not excluded')
