"""Independent real search with normalized homogeneous iterates.

Search in ordinary signs and near both sextic branches. Verify witnesses
using 75-digit Decimal and primitive integers. No third-party libraries.
"""
from decimal import Decimal as D, localcontext
from math import gcd, log
from random import Random

rng = Random(523899)


def xi(u, v, ln, steps):
    zero = type(u)(0)
    one = type(u)(1)
    w = one
    out = zero
    scale = max(abs(u), abs(v))
    u, v = u / scale, v / scale
    for _ in range(steps):
        u, v = u * (u - 8*v)**3, 64*v*(u+v)**3
        scale = max(abs(u), abs(v))
        w /= 4
        out += w * ln(scale/64) / 6
        u, v = u / scale, v / scale
    return out


def evaluate(co, decimal=False):
    a, b, c = co
    A, B, C = a**3, b**3, c**3
    disc = (A-B-C)**2-4*B*C
    if not disc or not a*b*c:
        return None
    if decimal:
        ln, steps = D.ln, 100
    else:
        ln, steps = log, 17
    cyc = [(a,b,c), (b,c,a), (c,a,b)]
    mark = [4*(j*k)**3 for j,k,i in cyc]
    h = [ln(max(abs(n),abs(disc)))/6 for n in mark]
    e = [z-ln(abs(disc))/6 for z in h]
    trop = sorted(e)[1]-min(e)
    residuals = [xi(n,disc,ln,steps) for n in mark]
    results = []
    for i, (a,b,c) in enumerate(cyc):
        n = (a*a+a*b+b*b)**2-c**3*(a+b)
        num, den = 4*n**3, c**6*disc
        mu = ln(max(abs(num), abs(den)))/6-h[(i+1)%3]-h[(i+2)%3]
        excess = e[i]-min(e)
        delta = mu-2*excess
        di = xi(num,den,ln,steps)-residuals[(i+1)%3]-residuals[(i+2)%3]
        results.append((delta, delta+di, residuals[i], excess, mu))
    return (1 if disc>0 else -1), trop, results


best = {}


def submit(co, decimal=False, group=''):
    ans = evaluate(co, decimal)
    if ans is None:
        return
    s, trop, result = ans
    for i,(delta,res,xi_i,x,mu) in enumerate(result):
        for name,val in [('defect',trop),('delta',delta),('R_inf',res),('Xi_inf',xi_i),
                         ('delta at x>3',delta),('mu',mu)]:
            if name=='delta at x>3' and x<=3:
                continue
            for edge in (-1,1):
                k = group,s,name,edge
                if k not in best or edge*val>edge*best[k][0]:
                    best[k] = val,co,i


def primitive(co):
    g = gcd(*co)
    return tuple(z//g for z in co)


for co in [(169,100,100), (1690,1000,999), (10000,10001,15934),
           (63,50,50), (169,100,99), (169,100,101),
           (16904,10000,10001), (100,100,169), (1000,1001,1),
           (1,1,1), (1,1,-1), (1,1,2), (1000000001, 1000000000, 1)]:
    with localcontext() as ctx:
        ctx.prec=75
        ans=evaluate(tuple(map(D,co)),True)
        print('witness',co,'sign/defect',ans[:2])
        for i,row in enumerate(ans[2]):
            print('  opposite',i,'delta, R_inf, Xi_inf, excess, mu',*(format(z,'.15g') for z in row))
for _ in range(13000):
    submit((1.,rng.uniform(-1.5,1.5),rng.uniform(-1.5,1.5)))
for _ in range(10000):
    b = 10.**rng.uniform(-9,0)
    c = 1.
    a0 = (b**1.5 + rng.choice((-1,1)))**2
    a = a0**(1/3)*(1+rng.choice((-1,1))*10**rng.uniform(-14,-0.5))
    if rng.random()<.25:
        a=-a
    submit((a,b,c))
for _ in range(9000):
    eps = 10**rng.uniform(-9,0)
    a = 1 + rng.uniform(-5,5)*eps**1.5
    submit((a,1.,rng.choice((-1,1))*eps))
# Local refinement at extrema with quantized rational witnesses.
for key in list(best):
    for step in (0.03,0.008,0.002,0.0004,0.00008,0.00001,0.000001,0.0000001):
        for _ in range(40):
            _,co,_ = best[key]
            submit(tuple(z + rng.uniform(-step,step)*max(.01,abs(z)) for z in co))
print('search extrema, 75-digit recomputation at primitive integer approximants')
for (group,s,name,edge),(v,co,i) in sorted(list(best.items())):
    H=10**22/max(map(abs,co))
    z=primitive(tuple(round(x*H) for x in co))
    with localcontext() as ctx:
        ctx.prec=75
        ans=evaluate(tuple(map(D,z)),True)
        if ans is None:
            continue
        s0,trop,rows=ans
        j={'delta':0,'R_inf':1,'Xi_inf':2,'delta at x>3':0,'mu':4}
        w=trop if name=='defect' else rows[i][j[name]]
        print(s,'min' if edge==-1 else 'max',name,format(w,'.17g'),z,i,'verified sign',s0)
# The raw real-Lattes range should include the special points exactly.
with localcontext() as ctx:
    ctx.prec=75
    for t in (D(-1),D(1),D(8),D(0),D(88),D('88.09081537009720576755')):
        print('Xi_inf at t =',t,format(xi(t,D(1),D.ln,100),'.30g'))

# Extra rational stress cases. With D very small relative to c^3, all
# three marks approach the real pole, despite c being the small coefficient.
with localcontext() as ctx:
    ctx.prec=75
    def as_line(a, b, c):
        H = D(10)**51
        return primitive(tuple(int((x*H).to_integral_value()) for x in (a,b,c)))

    for eps in (D('0.005'),D('0.00001'),D('0.00000001')):
        for perturb in (D('-1e-12'),D('1e-12'),-eps**5,eps**5):
            a = (2*(1+eps**D('1.5')).ln()/3).exp() + perturb
            co=as_line(a,D(1),eps)
            s,defect,rows=evaluate(tuple(map(D,co)),True)
            print('near cusp',co,'sign',s,'opposite c delta and R_inf',*(format(x,'.17g') for x in rows[0][:2]))
    # Near the positive D branch, target t(S_c)=1, where delta has a kink.
    lo, hi = D(4), D('4.06')
    for _ in range(150):
        z = (lo+hi)/2
        if 4*(9-2*z)**3 > z**3*(z-4):
            lo = z
        else:
            hi = z
    co = as_line(D(1),D(1),(((lo+hi)/2).ln()/3).exp())
    print('delta kink',co,format(evaluate(tuple(map(D,co)),True)[2][0][0],'.30g'))
    # Distinct positive primitive witnesses of both defects.
    for z in (D('4.8283'),D('3.9999')):
        co = as_line((z.ln()/3).exp(),D(1),D('0.999999'))
        print('distinct defect',co,format(evaluate(tuple(map(D,co)),True)[1],'.30g'))
    # D<0, all odd, b=c=1 mod 3 and a=-1 mod 3. The mark opposite a
    # has Xi_2=0 and Xi_3=-(log 3)/4. Approach a^3=4b^3 from below.
    b = 10**27+3
    ar = int((D(4).ln()/3).exp()*b)
    a = ar - (ar-5)%6
    co = primitive((a,b,b))
    a,b,c = co
    disc=(a**3-b**3-c**3)**2-4*(b*c)**3
    assert disc < 0 and a%6==5 and b%6==c%6==1
    assert 4*(b*c)**3 > 10**25*abs(disc)
    tt=xi(D(4*(b*c)**3),D(disc),D.ln,100)
    print('negative diagonal witness',co,'Xi total',format(tt-D(3).ln()/4,'.30g'))
    print('exact reference constants',D(3).ln()/3, D(3).ln()/4+D(2).ln()/3)

    # Turn the near-equality at the exact log endpoints into witnesses
    # against the inward-rounded four-decimal total off-diagonal interval.
    eps = D('0.00001')
    a0 = (2*(1+eps**D('1.5')).ln()/3).exp()+eps**5
    a, b, c = as_line(a0,D(1),eps)
    a += (1-a)%4
    b += (3-b)%4
    c += (2-c)%6
    co = primitive((a,b,c))
    R = evaluate(tuple(map(D,co)),True)[2][0][1]
    print('upper total off-diagonal residual witness',co,format(R+2*D(2).ln()/3,'.30g'))
    b = 10**15+1
    a = -b+next(j for j in range(0,18,2) if (j-2*b-3)%9==0)
    co = primitive((a,b,9))
    R = evaluate(tuple(map(D,co)),True)[2][0][1]
    print('lower total off-diagonal residual witness',co,format(R-D(3).ln(),'.30g'))
