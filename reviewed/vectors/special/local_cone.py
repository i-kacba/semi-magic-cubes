"""Macaulay ranks for the quadratic tangent cones in mixed characteristic."""
from itertools import combinations_with_replacement
from octic_lifts import EXTRA,next_digits
from sextic_exceptions import SEED

def macaulay(n,quadrics,p,d):
    monoms=list(combinations_with_replacement(range(n),d))
    index={t:i for i,t in enumerate(monoms)}
    piv={}
    rows=[[(k,v[i]) for k,v in quadrics.items() if v[i]%p] for i in range(len(quadrics[0,0]))]
    for m in combinations_with_replacement(range(n),d-2):
        for row in rows:
            x={index[tuple(sorted(m+k))]:b for k,b in row}
            while x:
                i=min(x);c=x[i]
                if i not in piv:
                    inv=pow(c,-1,p)
                    piv[i]={j:b*inv%p for j,b in x.items()}
                    break
                for j,b in piv[i].items():
                    v=(x.get(j,0)-c*b)%p
                    if v:x[j]=v
                    elif j in x: del x[j]
    return len(piv),len(index)

if __name__=='__main__':
    for p,d,ids,expected in [(11,6,SEED,[3]),(5,8,EXTRA[8],[10,49,125,252])]:
        n,q=next_digits(ids,p,d,return_quadrics=True)
        for k,r in enumerate(expected,2):
            rank,size=macaulay(n,q,p,k)
            assert rank==r
            print('prime',p,'root degree',d,'cone degree',k,'rank',rank,'of',size)
        assert rank==size
