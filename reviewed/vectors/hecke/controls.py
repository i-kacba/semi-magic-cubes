"""Small residue checks for the two full grids and rational repeated axes."""
from itertools import combinations
from math import prod
from neighbours import by_trope, pairing, r, roots
def data(P,Q):
    s=sum(P)-sum(Q)
    e2=sum(a*b for a,b in combinations(P,2))-sum(a*b for a,b in combinations(Q,2))
    e3=prod(P)-prod(Q)
    return s,e2,e3,e2*e2-4*s*e3
def field_control(label):
    D=-233349566335403570674885634751 if label=="real cubic" else -106875777024
    tests={}
    for p in range(7,10000,6):
        if any(p%d==0 for d in range(2,int(p**0.5)+1)):
            continue
        omega=next(w for w in range(2,p) if (w*w+w+1)%p==0)
        if label=="real cubic":
            P=(0,1147627,307173627)
            Q=(-373248,-4492125,-236029032)
        else:
            P=(0,297-216*omega,513+216*omega)
            Q=(1000,489+168*omega,321-168*omega)
        S,e2,e3,disc=data(P,Q)
        assert (disc-D)%p==0
        if not (S*disc)%p:
            continue
        s=next((x for x in range(1,p) if (x*x-disc)%p==0),None)
        cells=[(a-b)%p for a in P for b in Q]
        def symbol(x): return pow(x%p,(p-1)//3,p)
        if s is None or any(symbol(x)!=1 for x in cells):
            continue
        rho=(e2+s)*pow(2*S,-1,p)%p
        rho1=(e2-s)*pow(2*S,-1,p)%p
        def f(t): return prod(t-x for x in P)%p
        assert (f(rho)*f(rho1)*S**3-prod(cells))%p==0
        if symbol(f(rho))!=1:
            tests.setdefault("noncube f(rho)",(p,omega,s,f(rho),symbol(f(rho))))
        if symbol(S)!=1:
            tests.setdefault("noncube S",(p,omega,s,S%p,symbol(S)))
        if len(tests)==(2 if label=="real cubic" else 1):
            break
    assert "noncube f(rho)" in tests
    if label=="real cubic":
        assert "noncube S" in tests
        S=549215659
        missing=543202659
        assert pow(S,6,19)==pow(S*missing,6,19)==11
        assert pow(missing,10,31)==5
    print(label,tests)
    return tests
def finite_divisors():
    e=by_trope[0]
    h=[pairing(r,v)*pairing(e,v)%3 for v in roots]
    assert not any(h[:16])
    patterns={}
    for j,u in enumerate(combinations(range(6),3)):
        patterns.setdefault(len(set(u)&{0,1,2}),set()).add(h[16+j])
    assert patterns[0]==patterns[3]=={0} and patterns[1]|patterns[2]=={1,2}
    assert len(patterns[1])==len(patterns[2])==1
    print("mixed character by number of axis labels",patterns)
def cayley():
    # Coordinates on sum(x)=0. These equations do not require a hyperplane choice.
    x=(2,-3,6,9,-10,-4)
    t=sum(x[:3])
    a=[t-z for z in x[:3]]; b=[-t-z for z in x[3:]]
    assert sum(a)+sum(b)==0
    assert sum(z**3 for z in x)==-3*(prod(a)+prod(b))
    P=(1,3,7); Q=(-4,2,9); S=sum(P)-sum(Q)
    assert sum(p*z for p,z in zip(P,a))+sum(q*z for q,z in zip(Q,b))==-sum(p*z for p,z in zip(P,x[:3]))-sum((q+S)*z for q,z in zip(Q,x[3:]))
    for Q in ((-1,-1,-1),(-8,-8,-1),(-1,-8,-27)):
        P=(0,0,0)
        S,e2,e3,D=data(P,Q)
        assert D!=0 and prod(p-q for p in P for q in Q)==(-prod(Q))**3
        assert e2**2-4*S*e3==D
    print("Cayley-Salmon relations and three rational repeated-axis discriminants checked")
if __name__=="__main__":
    finite_divisors()
    cayley()
    for name in ("real cubic","Eisenstein"):
        field_control(name)
