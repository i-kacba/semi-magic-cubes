"""Paired class-group and root-number comparisons, with explicit missingness."""
from collections import Counter
import math

from residues import rank
from tables import csvout, read


def p_two(a,b):
    if not a+b:
        return 1.
    return min(1., 2*sum(math.comb(a+b,i) for i in range(min(a,b)+1))/2**(a+b))


def success(x):
    return x and x[0]!='timeout_or_error'


def audit():
    A = {r[0]:r for r in read('arithmetic.raw')}
    C = {r[0]:r for r in read('classes.raw')}
    mirrored = {r[0]:r for r in read('mirrored_ideals.raw')}
    rows = []
    ideals = []
    for id, row in C.items():
        _, d0, d1, d, m = row
        ranks = [sum(n%3==0 for n in group[0]) if success(group) else None for group in (d,m)]
        rows.append((id,d0,d1,*(str(group[0]) if success(group) else 'missing' for group in (d,m)),*ranks))
        if id<0:
            continue
        for field, a in [('E',d),('F',mirrored.get(id,[0,0,[]])[2])]:
            if not success(a) or not a[1]:
                continue
            e, z = a
            good = [v for used,v in z if used]
            nontrivial = sum(any(v) for v in good)
            span = rank([[x//(n//3) % 3 for x,n in zip(v,e) if n%3==0] for v in good])
            ideals.append((id,field,len(z),len(good),nontrivial,span))
    csvout('class_groups.csv','id d0 mirror_d0 D_invariant_factors mirror_invariant_factors D_3rank mirror_3rank',rows)
    csvout('ideal_spans.csv','id field marked_ideals ideal_cubes nonprincipal_cube_roots order_three_span',ideals)
    print('groups returned',Counter((i>0,success(row[3]),success(row[4])) for i,row in C.items()))
    for col,name in ((5,'D'),(6,'-3D')):
        B={row[0]:row for row in rows}
        for label, fn in [
            ('all',lambda x:True),('small',lambda x: abs(x[1]) < 10**25),
            ('real',lambda x:x[col-4]>0),('imaginary',lambda x:x[col-4]<0),
        ]:
            pairs=[(r[col], B[-i][col]) for i,r in B.items() if i>0 and -i in B and fn(r)
                   and r[col] is not None and B[-i][col] is not None]
            c=Counter((a>0,b>0) for a,b in pairs)
            more=sum(a>b for a,b in pairs)
            fewer=sum(a<b for a,b in pairs)
            print(name,label,len(pairs),'2x2',dict(c),'rank hist',sorted(Counter(pairs).items()),
                  'presence p',p_two(c[1,0],c[0,1]),'rank pr',more,fewer,p_two(more,fewer))
    for f in ('E','F'):
        a=[r for r in ideals if r[1]==f]
        print('ideal root stats',f,'rows',len(a),'totals', [sum(r[i] for r in a) for i in (2,3,4)],
              'grids with some nonprincipal',sum(r[4]>0 for r in a),
              'span histogram',Counter(r[-1] for r in a))
    cnt = Counter((r[-2],A[-i][-2]) for i,r in A.items() if i>0)
    print('root numbers (grid, control)',cnt,'paired p',p_two(cnt[-1,1],cnt[1,-1]))
    print('rank attempts',Counter(('not_requested' if r[-1]==[] else 'timeout' if r[-1] is None else str(r[-1]))
                                  for r in A.values()))
    print('total matched root sign classes',len(A)//2)


if __name__ == '__main__':
    audit()
