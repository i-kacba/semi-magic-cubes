"""Rational embedded images, normalization points and exceptional image points."""
from kummer_incidence import *
from math import gcd,lcm
from fractions import Fraction
def primitive(v):
    u=[Fraction(str(t)) for t in v];den=lcm(*(q.denominator for q in u))
    n=[int(t*den) for t in u];g=gcd(*n);sgn=next(t for t in n if t)>0
    return tuple((1 if sgn else -1)*t//g for t in n)
def cuberoot(x):
    a=abs(x);u=0;v=a+1
    while v-u>1:
        m=(u+v)//2
        if m**3<=a:u=m
        else:v=m
    return (u if x>=0 else -u) if u**3==a else None
def inverse_divisor(F,d):
    h=P(0)
    for n in range(1,6):
        w=basis(F,n);cols=w+[Z*g for g in w]
        M=P.matrix(n*d+2,len(cols),[g.polcoef(j,Z) for j in range(n*d+2) for g in cols])
        for col in M.matker():
            b=sum(t*g for t,g in zip(w,list(col)[len(w):]))
            if b!=0:h=P.gcd(h,b)
        if h!=0:break
    assert h!=0
    return h/P.gcd(h,h.deriv(Z)) if h.poldegree()>0 else h
def rational_points(forms,d):
    F=[P.Polrev(v,Z) for v in forms]
    exceptional=inverse_divisor(F,d)
    for f in F:exceptional=P.lcm(exceptional,f)
    out=set();upper=set()
    def check(v):
        root=tuple(cuberoot(t) for t in primitive(v))
        if None not in root:upper.add(root)
    for r,e in zip(*exceptional.factor()):
        v=[f%r for f in F];t=next(w for w in v if w!=0)
        v=[P.Mod(w,r)/P.Mod(t,r) for w in v]
        if all(z.lift().poldegree()<=0 for z in v):
            check([z.lift().polcoef(0,Z) for z in v])
    for u in (0,1,None):
        v=[f.subst(Z,u) if u is not None else f.polcoef(d,Z) for f in F]
        root=tuple(cuberoot(t) for t in primitive(v));assert None not in root
        out.add(root)
    upper.update(out)
    print('normalized images',sorted(out),'additional singular candidates',sorted(upper-out))
    assert upper == out and len(out) == 3
    return out,upper
if __name__=='__main__':
    for info,f,A,Q,F,h in split_input():
        if f.poldegree()!=1 or info[2]==3:continue
        print('rational',*info,flush=True)
        rational_points(F,info[2])
