"""Trope coordinates on P2 × P2 with four points fixed in the standard frame."""
from itertools import combinations
from math import prod
from dictionary import ALPHA, DELTA, FRAME, Q, bracket, comp, det, same_projective, transform, tropes
from roots import allpic, eroot, labels, parts, reflect, root_index, tr, translate_vals, weights

i = root_index(eroot(1, ALPHA))
j = root_index(eroot(1, DELTA))
q = [eroot(1,(a,4,5)) for a in range(4)]
r = allpic[0]
line = [eroot(1,ab+(4,)) for ab in combinations(range(4),2)]

def raw(z,w):
    pts = FRAME+[z,w]
    L = [bracket(pts,(a,4,5)) for a in range(4)]
    N = [bracket(pts,ab+(4,))*bracket(pts,ab+(5,)) for ab in combinations(range(4),2)]
    def Q1(v):
        a,b,c = v
        return a*(b-c)
    def Q2(v):
        a,b,c = v
        return b*(a-c)
    J = Q1(z)*Q2(w)-Q2(z)*Q1(w)
    return L+N+[J]

EXPS = []
for T in parts:
    mul = translate_vals([weights(v)[T] for v in allpic],(i,j))
    EXPS.append([mul[root_index(v)] for v in q+line+[r]])

def factor(rawvals, exps):
    return prod(x for x,e in zip(rawvals,exps) if e)

def formula(z,w):
    vals = raw(z,w)
    return [s*factor(vals,e) for s,e in zip(SIGNS,EXPS)]

def exact(z,w):
    pts = FRAME+[z,w]
    return tropes(transform(transform(pts,DELTA),ALPHA))

z = (Q(1),Q(2),Q(5))
w = (Q(1),Q(3),Q(7))
ratios = [v/factor(raw(z,w),e) for v,e in zip(exact(z,w),EXPS)]
SIGNS = [s/ratios[0] for s in ratios]
assert all(s in [-1,1] for s in SIGNS)
for T,e,s in zip(parts,EXPS,SIGNS):
    print(T, int(s), tuple(i for i,v in enumerate(e) if v))
for a in range(2,9):
    for b in range(3,10):
        z,w=(Q(1),Q(a),Q(a*a+2)),(Q(1),Q(b),Q(3*b-1))
        if all(raw(z,w)):
            assert same_projective(exact(z,w),formula(z,w))
print("Norm-coordinate factors verified")
