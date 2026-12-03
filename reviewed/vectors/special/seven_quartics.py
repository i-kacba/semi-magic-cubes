"""Refine the three quartic orbits at 7 by individual phases and lift order."""
from itertools import permutations, product
from cover_census import group, classes, symmetric, act, normalize, orbit_counts
from good_lifts import rectangles, obstruction
from collapsed_product import mul,lin,rref

P=7
SEEDS=[
    (1,2401,2402,7210,1034,1253,7245,346,434),
    (1,2402,2403,7210,1253,1092,7245,434,462),
    (353,407,531,1084,1278,1350,2922,2923,2925)]
PERMS=[tuple(3*j+i if tr else 3*i+j for i in r for j in c)
       for tr in (False,True) for r in permutations(range(3)) for c in permutations(range(3))]

def forms(ids):return [[n//P**j%P for j in range(5)] for n in ids]
def original():
    D=[1,1,1]
    L=[4,2]  # a=0, h=x, k=1
    Y= [[0,-4,-2],lin((2,D),(-1,L+[0]))]
    Y.append(lin((-1,Y[0]),(-1,Y[1])))
    return [lin((1,mul(y,y)),(2,mul(D,D))) for y in Y]+[
        mul(D,lin((1,D),(sgn,y))) for sgn in (1,-1) for y in Y]

def equivalences(a,base,G):
    ordered={tuple(normalize(base[j],P) for j in perm):perm for perm in PERMS}
    for g in G:
        cols=symmetric(g,4,P)
        moved=[act(cols,v,P) for v in a]
        perm=ordered.get(tuple(normalize(v,P) for v in moved))
        if perm is None:continue
        scalars=[]
        for v,j in zip(moved,perm):
            i=next(i for i,t in enumerate(v) if t)
            scalars.append(v[i]*pow(base[j][i],-1,P)%P)
        scaled=normalize(scalars,P)
        if all(x in (1,2,4) for x in scaled):
            yield g,perm,tuple({1:0,2:1,4:2}[x] for x in scaled)

def lifts(A):
    a=[q[:] for q in A]
    J=[]
    for i,q in enumerate(a):
        s=[3*t for t in mul(q,q)]
        for k in range(5):
            f=[[0]*13 for _ in a];f[i][k:k+9]=s
            J.append(rectangles(f))
    assert len(rref(J,[0]*52,P)[1])==4
    m=P
    for exponent in range(2,7):
        eq=rectangles([mul(q,mul(q,q)) for q in a])
        assert all(t%m==0 for t in eq)
        sol=rref(J,[-t//m for t in eq],P)
        if sol is None:return exponent
        a=[[t+m*sol[0][i*5+k] for k,t in enumerate(q)] for i,q in enumerate(a)]
        m*=P
    raise AssertionError('no obstruction found')

def real_boundary(e):
    # At S=0 only Z survives; elsewhere Y/S permutes (0,+sqrt(-3),-sqrt(-3)).
    if e[:3] in ((0,1,2),(0,2,1)):return True
    if e[:3]!=(0,0,0):return False
    return sorted(e[3:6])==[0,1,2] and all((x+y)%3==0 for x,y in zip(e[3:6],e[6:]))


def original_types(G,cl,phases):
    groups={'rational':{},'boundary':{},'no real point':{}}
    assert sum(map(real_boundary,phases))==1464
    for g,perm,u in equivalences(original(),original(),G):
        assert not any(u)
        for w in groups.values():w[g]=0
        for e in phases:
            if all((e[j]-e[perm[j]]+e[perm[0]])%3==0 for j in range(9)):
                label='rational' if not any(e) else 'boundary' if real_boundary(e) else 'no real point'
                groups[label][g]+=1
    for label,w in groups.items():
        counts=orbit_counts(G,cl,list(w),2,P,w)
        print(label,'quartic',counts[1],'double covers',counts[2])

def main():
    G=group(P);cl=classes(G,P)
    phases=[(0,)+s for s in product(range(3),repeat=8)]
    for i,seed in enumerate(SEEDS):
        a=forms(seed)
        weights={}
        for g,perm,u in equivalences(a,a,G):
            assert g not in weights
            weights[g]=sum(all((s[j]+u[j]-s[perm[j]]+s[perm[0]])%3==0 for j in range(9)) for s in phases)
        counts=orbit_counts(G,cl,list(weights),2,P,weights)
        matches=list(equivalences(a,original(),G))
        jac,first=obstruction(P,seed)
        if i==2:
            assert matches and jac==40 and first
            label='original phase orbit; quadratic obstruction verified'
        else:
            assert not matches and jac==41
            n=lifts(a)
            assert n==(4 if i==0 else 2)
            label=f'first impossible modulus 7^{n}'
        print('seed',i+1,'Jacobian',jac,'phase stabilizer',len(weights),
              'unquotiented quartic and double-cover counts',counts[1],counts[2],label)

    original_types(G,cl,phases)

if __name__=='__main__':main()
