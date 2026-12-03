"""Finite-prime certificates rejecting every other double-six on full controls."""
from collections import Counter
from math import isqrt
from dictionary import Q, Quad, grid_data, lift, tropes
from roots import refl_pt, sibling_words

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def at(v, p, roots):
    if isinstance(v, Quad):
        inner = roots[:-1]
        return (at(v.a,p,inner)+at(v.b,p,inner)*roots[-1]) % p
    v=Q(v)
    return (v.numerator*pow(v.denominator,-1,p)) % p

def sibling_reductions(P,R,radical):
    D = grid_data(P,R)[3]
    F = lift(P,R)
    undetermined = {i for i in range(1,36)}
    out = {}
    coords = {}
    for i,word in sibling_words().items():
        if not i:
            continue
        pts=F
        for k in reversed(word):
            pts=refl_pt(pts,k)
        coords[i]=tropes(pts)
    for p in range(7,500,6):
        if not prime(p):
            continue
        if radical is not None and pow(radical%p,(p-1)//3,p)!=1:
            continue
        first = [()] if radical is not None else [(a,) for a in range(p) if (a*a+3)%p==0]
        for base in first:
            d = at(D,p,base)
            if d==0:
                continue
            droot = next((a for a in range(p) if (a*a-d)%p==0),None)
            if droot is None:
                continue
            for i in list(undetermined):
                try:
                    v=[at(x,p,base+(droot,)) for x in coords[i]]
                except ValueError:
                    continue
                if all(v) and max(Counter(pow(x,(p-1)//3,p) for x in v).values())<9:
                    undetermined.remove(i)
                    out[i]=p
        if not undetermined:
            break
    return Counter(out.values()),undetermined

P = list(map(Q,(0,1147627,307173627)))
R = list(map(Q,(-373248,-4492125,-236029032)))
print("Real cubic field:",sibling_reductions(P,R,543202659))
w = Quad(Q(-1,2),Q(1,2),Q(-3))
P = [w*0,w*(-216)+297,w*216+513]
R = [w*0+1000,w*168+489,w*(-168)+321]
print("Eisenstein field:",sibling_reductions(P,R,None))
