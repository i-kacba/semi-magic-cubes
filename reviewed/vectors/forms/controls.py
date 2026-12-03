"""Exact control calculations. Run with python -B from any directory."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
KILL = runpy.run_path(str(HERE.parent / 'kill/check.py'))
I = range(3)
POS = tuple(product(I, repeat=2))
PERMS = list(permutations(I))
EVEN = [PERMS[i] for i in [0, 3, 4]]
ODD = [p for p in PERMS if p not in EVEN]


def transform(m):
    return [[next(m[i, p[i]] for i in I if p[i] == q[i]) for p in EVEN] for q in ODD]


def cubes_and_forms(matrix, d):
    forms = []
    for t in (matrix, list(zip(*matrix))):
        x,y,z = t
        for i in I:
            j,k = (i+1)%3, (i+2)%3
            # Both determinants computed directly from tensor slices.
            a,b,c = x[j]*x[k], y[j]*y[k], z[j]*z[k]
            mid = x[k]*y[k]+x[j]*y[j]-x[i]*y[i]
            assert mid == a+b-c
            assert mid*mid-4*a*b == d
            forms.append((a,mid,b,c))
    return forms


def reduce_quad(a,b,c):
    while True:
        k=(a-b)//(2*a)
        b,c=b+2*k*a,c+k*b+k*k*a
        if c<a:
            a,b,c=c,-b,a
            continue
        if a==c or abs(b)==a:
            b=abs(b)
        return a,b,c


def check_geometry(p,q):
    m = {(i,j):p[i]-q[j] for i,j in POS}
    s=sum(p)-sum(q)
    u3={}; ell={}
    for i,j in POS:
        v=prod(m[i,k] for k in I if k!=j)
        w=prod(m[k,j] for k in I if k!=i)
        u3[i,j]=v*w
        ell[i,j]=v+w-s*m[i,j]
    d=ell[0,0]**2-4*u3[0,0]
    f=cubes_and_forms(transform(m),d)
    assert len({tuple(sorted((a,b,c))) for a,_,b,c in f})==6
    assert len(set(u3.values()))>=5
    assert all(v*v-4*u3[k]==d for k,v in ell.items())
    return m,ell,u3,f,d


def prime_factors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0: n//=p
        p+=1 if p==2 else 2
    if n>1: yield n


def valuation(n,p):
    if n==0: return float('inf')
    e=0
    while n%p==0: e+=1; n//=p
    return e


def max_order_cube(u,t,primes):
    for p in primes:
        if u%p==0:
            l=valuation(t,p)
            if 2*l<3*valuation(u,p) and l%3: return False
    return True


def virtual_dimension(m,ell,u3,d):
    marks=[(KILL['zcube'](u3[k]),ell[k]) for k in [(0,0),(0,1),(1,0)]]
    primes=set().union(*(set(prime_factors(root)) for v in m.values() if (root:=KILL['zcube'](v)) is not None))
    n=0
    for coefs in product((-1,0,1),repeat=3):
        a,b,den,u=1,0,1,1
        for k,(v,t) in zip(coefs,marks):
            if k:
                a,b=a*t+b*k*d,b*t+a*k; den*=2; u*=v
        assert 2*a%den==0 and a*a-d*b*b==den*den*u**3
        n+=max_order_cube(u,2*a//den,primes)
    return (1,3,9,27).index(n)


def rational_controls():
    counts=Counter(); wells=Counter(); good=Counter(); first_bad=None; virtual=Counter(); prim_grids=0; max_marks=0; normalized=Counter(); witnesses=Counter()
    for p,q in KILL['grids'](KILL['seeds'],400):
        m,ell,u3,forms,d=check_geometry(p,q)
        counts['grids']+=1
        marks=[(k,KILL['zcube'](v)) for k,v in u3.items() if KILL['zcube'](v) is not None]
        clean=[(k,u) for k,u in marks if gcd(u,ell[k])==1]
        virtual[d<0,virtual_dimension(m,ell,u3,d)]+=1
        scale=gcd(*(KILL['zcube'](v) for v in m.values() if KILL['zcube'](v) is not None))
        dilation=prod(p0**min(valuation(scale,p0),valuation(m[2,2],p0)//3) for p0 in prime_factors(scale))
        prim_grids+=dilation==1
        normalized[sum(gcd(u//dilation**4,ell[k]//dilation**6)==1 for k,u in marks)]+=1
        for k,u in marks:
            if dilation==1 and gcd(u,ell[k])!=1: witnesses['bad on primitive inputs']+=1
        primes=set().union(*(set(prime_factors(KILL['zcube'](v))) for v in m.values() if KILL['zcube'](v) is not None))
        max_marks+=sum(max_order_cube(u,ell[k],primes) for k,u in marks)
        assert len(marks)==5
        good[len(clean)]+=1
        for k,u in marks:
            if first_bad is None and gcd(u,ell[k])>1:
                first_bad=(p,q,k,u,ell[k],gcd(u,ell[k]),d)
        for k,u in clean:
            counts['clean rational marks']+=1
            if d<0 and 4*u<abs(d): counts['clean imaginary cell individually nonprincipal']+=1
        clean_forms=[gcd(a,b,c)==1 for a,b,c,_ in forms]
        counts['primitive raw forms']+=sum(clean_forms)
        for v in [clean_forms[:3],clean_forms[3:]]:
            counts['projective parity triples']+=all(v)
        cube_fs=[f for f in forms if all(KILL['zcube'](x) is not None for x in (f[0],f[2],f[3]))]
        assert len(cube_fs)==2
        counts['primitive cube-superbase forms']+=sum(gcd(a,b,c)==1 for a,b,c,_ in cube_fs)
        if d<0:
            counts['negative grids']+=1
            assert isqrt(-3*d)**2!=-3*d
            well=sum(2*max(a,b,c)<=a+b+c for a,_,b,c in forms)
            if all(x!=0 for x in ell.values()): assert well==6-2*sum(x>0 for x in ell.values())
            wells[well]+=1
            red=[reduce_quad(a,b,c) for a,b,c,_ in forms]
            keys={(a,abs(b),c) for a,b,c in red}
            counts['negative grids with any GL2 collision']+=len(keys)<6
            for a,b,c,_ in forms:
                assert reduce_quad(a,b,c)==reduce_quad(c,-b,a)
    print('primitive grids',prim_grids,'maximal-order cube marks',max_marks,'virtual dimensions by negative flag',sorted(virtual.items()))
    print('clean marks per cube-primitive normalization',sorted(normalized.items()),witnesses)
    print('rational',sorted(counts.items())); print('projective marks per grid', sorted(good.items()))
    print('marked wells per negative grid', sorted(wells.items())); print('first bad rational mark',first_bad)


def full_field_controls():
    p=(0,1147627,307173627); q=(-373248,-4492125,-236029032); j=543202659
    m,ell,u3,forms,d=check_geometry(p,q)
    roots={k:(1,1) if m[k]==j else (KILL['zcube'](m[k]),0) for k in POS}
    assert all(a**3*j**e==m[k] for k,(a,e) in roots.items())
    for k in POS:
        arms=[roots[x] for x in POS if sum(a==b for a,b in zip(k,x))==1]
        n=prod(a for a,e in arms); e=sum(e for a,e in arms); assert n**3*j**e==u3[k]
    print('real cubic',d,'contents',[gcd(a,b,c) for a,b,c,_ in forms], 'well count',sum(2*max(a,b,c)<=a+b+c for a,_,b,c in forms),'distinct u',len(set(u3.values())))
    # The published class is dependency-free except for its check import.
    old=sys.modules.pop('check',None); sys.path.insert(0,str(HERE.parent/'descent'))
    try: Q=runpy.run_path(str(HERE.parent/'descent/controls.py'))['Quadratic']
    finally:
        sys.path.pop(0); sys.modules.pop('check',None)
        if old is not None: sys.modules['check']=old
    w=Q(0,1,u=-1,v=-1)
    rr=[-10+w*0,-2+2*w,2-2*w,4-4*w,-7+w,-8+w,-4+4*w,1-8*w,1-7*w]
    p=(0,297-216*w,513+216*w); q=(1000,489+168*w,321-168*w)
    m={(i,j):p[i]-q[j] for i,j in POS}; roots={k:next(a for a in rr if a.cube()==v) for k,v in m.items()}
    d=-106875777024; assert len(cubes_and_forms(transform(m),d))==6
    for i,j in POS:
        v=prod(roots[i,k] for k in I if k!=j); w0=prod(roots[k,j] for k in I if k!=i)
        u=v*w0; l=v.cube()+w0.cube()+1000*m[i,j]
        assert l*l-4*u.cube()==d
    print('Eisenstein: six face forms, nine cube norms; D =',d)


def code_lengths():
    # Every residue matrix has entries in {0,1,2}. If the minimal possible
    # length is <=12, each lift of that length has every entry in [-12,12].
    # A row-minus-column zero-sum lift is determined by its first row and
    # first column. Enumerate only vectors lying in this l1 ball.
    # A zero-sum lift has positive weight = negative weight <=6. In an
    # additive matrix two rows differ by a constant and hence by at most 4
    # (their combined l1 weight >= 3 times this difference).
    best={}; short=set()
    for r1,r2 in product(range(-4,5),repeat=2):
        for a,b in product(range(-6,7),repeat=2):
            c=-r1-r2-a-b
            e=tuple(y+x for y in (0,r1,r2) for x in (a,b,c)); n=sum(map(abs,e))
            if n<=12:
                if n==4: short.add(e)
                k=tuple(x%3 for x in e);best[k]=min(best.get(k,20),n)
    assert len(best)==81 and Counter(best.values())=={0:1,4:18,6:12,8:48,12:2}
    assert len(short)==18
    assert {tuple(s*(int(i==k)-int(j==l)) for k,l in POS) for i,j in POS for s in (-1,1)}==short
    print('coset l1 minima',sorted(Counter(best.values()).items()))


def synthetic_collisions():
    p=(1,2,7); q=(0,-2,-4)
    _,_,_,forms,d=check_geometry(p,q)
    red=[reduce_quad(a,b,c) for a,b,c,_ in forms]
    assert d==-671 and red[0]==red[2]==(6,-1,28)
    p=(1,2,18); q=(0,-9,-15)
    _,_,_,forms,d=check_geometry(p,q)
    red=[reduce_quad(a,b,c) for a,b,c,_ in forms]
    assert d==-239 and red[0]==red[5]==(4,-1,15) and red[2]==(6,-1,10) and red[3]==(6,1,10)
    print('positive noncube examples: proper equality at D=-671 and -239, inverse at D=-239')


def local_example():
    p=(125,1,11); q=(0,-6,-21)
    m,l,u,_,d=check_geometry(p,q)
    assert len(set(m.values()))==9 and all(v%5 or v==125 for v in m.values())
    print('5-adic local grid',p,q,d,'cell (0,1), values L, u^3',l[0,1],u[0,1])


if __name__=='__main__':
    rational_controls(); full_field_controls(); code_lengths(); synthetic_collisions(); local_example()
