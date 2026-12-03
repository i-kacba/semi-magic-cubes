"""Intersection flats of the graphic arrangement of K_3,3."""
from itertools import combinations
from collections import Counter

edges=[(i,3+j) for i in range(3) for j in range(3)]
flats={}
for size in range(10):
    for subset in combinations(edges,size):
        blocks=[{i} for i in range(6)]
        for i,j in subset:
            a=next(b for b in blocks if i in b)
            b=next(b for b in blocks if j in b)
            if a!=b:
                blocks.remove(b)
                a.update(b)
        rank=6-len(blocks)
        if rank in (0,5):
            continue
        closure=tuple(edge for edge in edges if any(set(edge)<=b for b in blocks))
        flats[closure]=rank
counts=Counter((k,len(f)) for f,k in flats.items())
print('rank, number of incident hyperplanes, number of flats')
print(sorted((k,m,n) for (k,m),n in counts.items()))
assert [(k,m,n) for (k,m),n in counts.items() if 3*k<2*m+1]==[(4,6,6)]
