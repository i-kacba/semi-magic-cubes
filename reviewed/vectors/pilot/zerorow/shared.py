"""Check both local packet conditions at shared rational marks in the 400 controls."""
from collections import Counter
import contextlib
import csv
from fractions import Fraction
import io
from itertools import permutations
from math import prod
from pathlib import Path
import runpy

here=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    P=runpy.run_path(str(here.parent/'packet/controls.py'))
rows=iter(csv.DictReader((here.parent/'lines/control_results.csv').open()))
counts=Counter()
for number,(shifts,cols) in enumerate(P['K']['grids'](P['K']['seeds'],400),1):
    _,L,U,_,D=P['source']['check_geometry'](shifts,cols)
    r,s=next(rows),next(rows)
    v=P['scale'](D,int(r['d']))
    perms=[[ (i,int(j)) for i,j in enumerate(row['permutation'])] for row in (r,s)]
    c,=set(perms[0])&set(perms[1])
    i=c[0]
    js=[]
    line_products=[]
    total=prod(x-y for x in shifts for y in cols)
    for row,perm in zip((r,s),perms):
        A,B,C=[int(row[k])**3 for k in ('a','b','c')]
        assert (A+B-C)**2-4*A*B==D
        cubes=(A,B,C);js.append(Fraction(cubes[(i+1)%3]*cubes[(i+2)%3],D))
        roots=[Fraction(int(row[k]),v) for k in ('a','b','c')]
        a,b,b2=roots[i],roots[(i+1)%3],roots[(i+2)%3]
        u=b*b2
        Lc=Fraction(L[c],v**3)
        assert a**3-b**3-b2**3==Lc
        assert (a*b)**3==b**6+Lc*b**3+u**3
        assert (b**3-b2**3)**2==a**6-2*Lc*a**3+D//v**6
        transversal_product=prod(shifts[j]-cols[k] for j,k in perm)
        line_products.append(A*B*C)
        assert line_products[-1]*transversal_product==total
    assert js[0]==js[1]==Fraction(U[c],D)
    assert line_products[0]!=line_products[1]
    counts['common invariants']+=1
    points={z:(Fraction(4*P['K']['zcube'](U[z]),v*v),Fraction(4*L[z],v**3))
            for z in set(perms[0])|set(perms[1])}
    for p in P['source']['prime_factors'](v):
        if P['val'](points[c][0],p)>=0:continue
        if any(P['val'](points[z][0],p)<0 for z in points if z!=c):continue
        e=-P['val'](points[c][1],p)//3
        for perm in perms:
            a,b=[points[z] for z in perm if z!=c]
            assert P['val'](a[1]+b[1],p)==3*e+3*P['val'](a[0],p)
            assert P['residue']((a[0]/b[0])**3,p**(3*e))==1
        counts['isolated in both']+=1
        counts['good' if (6*(D//v**6))%p else 'bad']+=1
assert next(rows,None) is None and counts['common invariants']==400
print(dict(counts))

for scale,other in ((3,2),(36,19)):
    roots=(other,scale,scale)
    for perm in permutations(range(3)):
        coeff=[roots[perm[(i+1)%3]]*roots[perm[(i+2)%3]] for i in range(3)]
        assert len(set(coeff))==2
    print(f"Repeated rows {roots}: all six lines contain a rational flex")

