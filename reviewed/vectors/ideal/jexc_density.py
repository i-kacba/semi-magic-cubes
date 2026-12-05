"""How big is the exceptional locus J_exc of ../etale/REPORT.md section 4?

Sample points of the grid variety over F_p at which all six Fermat lines split, run the child's third-jet
Macaulay test (same functions, imported), and count rank failures.  A failure rate ~ c/p means J_exc contains
a divisor; ~ c/p^2 means codimension two; none means the certificate is generic on the sampled chart.
Also record whether the failing points have repeated cells.
Run: nice -n 19 python3 -B jexc_density.py [p] [tries]
"""
import sys
from itertools import product, combinations
from math import prod
from random import Random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'etale'))
import jets
P = int(sys.argv[1]) if len(sys.argv) > 1 else 101
TRIES = int(sys.argv[2]) if len(sys.argv) > 2 else 60000
assert P % 3 == 2 or True
jets.p = P
import third_jets
third_jets.p = P
from jets import inv, pairs, matrix4, monomials, reduce_rows
from third_jets import logs

def cube_root(a):
    # p = 2 mod 3: unique cube root
    return pow(a, (2*P-1)//3, P)

def test(roots, points):
    e=[[int(i==j) for j in range(4)] for i in range(4)]
    A=list(zip(*[logs(roots,points,[v]) for v in e]))
    pivot=next((inds for inds in combinations(range(12),4) if reduce_rows([A[i] for i in inds],4)[0]==4), None)
    if pivot is None: return 'tangent'
    zero=[0]*4
    def correction(res):
        return [r[-1] for r in reduce_rows([list(A[i])+[-res[i]] for i in pivot],4)[1]]
    def jetsf(v):
        q=logs(roots,points,[v,zero]); a=correction(q)
        rq=[(t+sum(y*z for y,z in zip(row,a)))%P for t,row in zip(q,A)]
        h=logs(roots,points,[v,a,zero]); b=correction(h)
        rh=[(t+sum(y*z for y,z in zip(row,b)))%P for t,row in zip(h,A)]
        return rq,rh
    forms=[]
    for deg in (2,3):
        mons=monomials(deg); rows=[]
        for v in product(range(deg+1),repeat=4):
            if sum(v)!=deg: continue
            rows.append([prod(v[i] for i in m) for m in mons]+jetsf(v)[deg-2])
        rank,matrix=reduce_rows(rows,len(mons))
        if rank!=len(mons): return 'interp'
        forms += [(deg,list(q)) for q in zip(*[r[len(mons):] for r in matrix]) if any(q)]
    mons=monomials(4); rows=[]
    for deg,f in forms:
        for m in monomials(4-deg):
            row=[0]*len(mons)
            for term,val in zip(monomials(deg),f):
                row[mons.index(tuple(sorted(m+term)))]=val
            rows.append(row)
    rk,_=reduce_rows(rows,len(mons))
    return rk

assert P % 3 == 2, "use p = 2 mod 3 so that every cell has a unique cube root"
rng=Random(11); split=0; res={}; bad=[]
for _ in range(TRIES):
    x=[rng.randrange(P) for _ in range(4)]
    cells=[v%P for v in matrix4(x,1)]
    if 0 in cells: continue
    roots=[cube_root(a) for a in cells]
    points=[]
    for line in pairs:
        a,b,c=[roots[i]*roots[j]%P for i,j in line]
        ic=inv(c)
        coords=[(t,-(a*t+b)*ic%P) for t in range(P)]
        coords=[(t,z) for t,z in coords if (t**3+1+z**3)%P==0]
        if len(coords)!=3 or any(t*z%P==0 for t,z in coords): break
        points.append(coords[:2])
    if len(points)!=6: continue
    split+=1
    r=test(roots,points)
    res[r]=res.get(r,0)+1
    if r!=35: bad.append((x,len(set(cells)),r))
print('p',P,'tries',TRIES,'fully split points',split)
print('outcome counts',res)
print('failures with 9 distinct cells',sum(1 for b in bad if b[1]==9),'with repeated cells',sum(1 for b in bad if b[1]<9))
print('first failures',bad[:8])
