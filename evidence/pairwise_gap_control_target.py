import sys, math, array
from fractions import Fraction as F
def icbrt(n):
    r=round(n**(1/3))
    while r**3>n: r-=1
    while (r+1)**3<=n: r+=1
    return r
def isqrt_exact(n):
    if n<0: return None
    r=math.isqrt(n); return r if r*r==n else None
def factor_small(n,spf):
    d={}
    while n>1:
        p=spf[n]; n//=p; d[p]=d.get(p,0)+1
    return d
def fac_c(c):
    d={};p=2
    while p*p<=c:
        while c%p==0: d[p]=d.get(p,0)+1; c//=p
        p+=1
    if c>1: d[c]=d.get(c,0)+1
    return d
def add(P,Q,c):
    (x1,y1),(x2,y2)=P,Q
    if P==Q:
        dx,dy=y1*y1,-x1*x1
        b=3*x1*dx*dx+3*y1*dy*dy; cc=dx**3+dy**3
        if cc==0: return None
        t=-b/cc
    else:
        dx,dy=x2-x1,y2-y1
        a=3*x1*x1*dx+3*y1*y1*dy; cc=dx**3+dy**3
        if cc==0: return None
        t=a/cc
    R=(x1+t*dx,y1+t*dy)
    assert R[0]**3+R[1]**3==c
    return (R[1],R[0])
def mixed_from(P,c):
    a,b=P
    if a>0>b: return (a,-b)
    if b>0>a: return (b,-a)
    Q=P
    for n in range(2,12):
        Q=add(Q,P,c)
        if Q is None: return None
        a,b=Q
        if a>0>b: return (a,-b)
        if b>0>a: return (b,-a)
    return None
def search(c,Zmax,spf):
    fc=fac_c(c)
    for Z in range(1,Zmax+1):
        d=dict(fc)
        for p,e in factor_small(Z,spf).items(): d[p]=d.get(p,0)+3*e
        n=c*Z**3
        lim=icbrt(4*n)
        divs=[1]
        for p,e in d.items():
            nd=[]
            for x in divs:
                y=x
                for k in range(e+1):
                    if y>lim: break
                    nd.append(y); y*=p
            divs=nd
        for u in divs:
            v=n//u
            w=isqrt_exact(4*v-u*u)
            if w is None or w%3 and False: pass
            # 4v-u^2 = 3 w^2
            t=4*v-u*u
            if t%3: continue
            w=isqrt_exact(t//3)
            if w is None or (u+w)%2: continue
            X=(u+w)//2; Y=(u-w)//2
            if Y==0 or X==Y: continue  # torsion-ish (c cube or 2*cube)
            P=(F(X,Z),F(Y,Z))
            m=mixed_from(P,c)
            if m: return Z,P,m
    return None
if __name__=="__main__":
    Zmax=int(sys.argv[1]); cs=[int(x) for x in sys.argv[2:]]
    spf=array.array('I',[0])*(Zmax+1)
    for i in range(2,Zmax+1):
        if spf[i]==0:
            for j in range(i,Zmax+1,i):
                if spf[j]==0: spf[j]=i
    for c in cs:
        r=search(c,Zmax,spf)
        if r:
            Z,P,(w,u)=r
            print(c,"FOUND Z=",Z,"w=",w,"u=",u, "check", w**3-u**3==c, flush=True)
        else: print(c,"none up to",Zmax,flush=True)
