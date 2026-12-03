"""Verify the per-class exceptional indices and report survivors of the table."""
from census import HERE,V,mul,add,reduce_point
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
import csv

def read(file): return list(csv.DictReader(file.open()))
rows=read(HERE/'certificates.csv'); prim=read(HERE/'primitive.csv'); old=read(V/'zeroaxis/sextic.csv')
assert [r['d'] for r in rows]==[r['d'] for r in prim]==[r['d'] for r in old if r['unconditional']=='1' and r['rank']=='1']
assert len(rows)==116 and not any(int(r['triples_mod_p_and_q']) for r in rows)
checked=0; patterns=Counter(); surviving=[]
for r,m in zip(rows,prim):
    d=int(r['d']); G=tuple(F(r[x]) for x in ('Gx','Gy')); assert r['max_abs_n']==m['max_abs_n']
    assert m['without_good_CM']==m['without_good_ordinary']
    exc=tuple(map(int,m['without_good_CM'].split())); patterns[exc]+=1
    for c in exc:
        Y=[None]+[mul(G,i)[1] for i in range(1,c+1)]
        for a,b in combinations(range(1,c),2):
            for i,j in product((-1,1),repeat=2):
                checked+=1; assert i*j*Y[a]*Y[b]+i*Y[a]*Y[c]+j*Y[b]*Y[c]!=-16*d
for rank in ('2','3'):
    surviving.append([int(r['d']) for r in old if r['unconditional']=='1' and r['rank']==rank])
assert list(map(len,surviving))==[34,1]
print('exact signed pure-multiple triples on CM-exception indices',checked)
print('exception sets and counts',sorted(patterns.items()))
print('rank two',surviving[0]); print('rank three',surviving[1])
print('first modular triples',sum(int(r['triples_mod_p']) for r in rows),'second',sum(int(r['triples_mod_p_and_q']) for r in rows))
print('CM checks by height and exact support',*[sum(int(r[key]) for r in prim) for key in ('by_height','by_exact_support')])
G=(1,7); g=reduce_point(G,11)
assert mul(g,12,11) is None and mul(g,6,11) is not None and mul(g,4,11)==(0,2)
print('inert counterexample: d=3, G=(1,7), p=11, ord=12, 4G reduces to (0,2)')
P=(24,144); A=mul(P,2); B=mul(P,3)
assert A==(-12,72) and B==(-8,-80) and P[1]*A[1]+P[1]*B[1]+A[1]*B[1]==-6912
print('exceptional rational packet',P,A,B)
