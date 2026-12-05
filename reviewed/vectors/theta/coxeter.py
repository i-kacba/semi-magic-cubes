"""Gram diagrams and ideal vertices of ACT's two relevant real chambers."""
from itertools import combinations, permutations
from math import gcd, prod

CHAMBERS = (
    ((-1, 1, 1, 1, 1), ((0,1,-1,0,0), (0,0,1,-1,0), (0,0,0,1,-1),
                           (0,0,0,0,1), (1,-1,-1,-1,0))),
    ((-1, 1, 1, 1, 3), ((0,1,-1,0,0), (0,0,1,-1,0), (0,0,0,1,0),
                           (0,0,0,0,1), (1,0,0,0,-1), (1,-1,-1,-1,0),
                           (3,-3,0,0,-1))),
)


def det(rows):
    n = len(rows)
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2)) *
               prod(rows[i][p[i]] for i in range(n)) for p in permutations(range(n)))


def dot(a, b, q):
    return sum(ai*bi*qi for ai,bi,qi in zip(a,b,q))


def vertices(q, roots):
    for subset in combinations(roots,4):
        rows = [tuple(x*y for x,y in zip(q,root)) for root in subset]
        v = tuple((-1)**i * det([row[:i]+row[i+1:] for row in rows]) for i in range(5))
        if v[0] < 0:
            v = tuple(-x for x in v)
        if v[0] and dot(v,v,q) == 0 and all(dot(v,r,q)<=0 for r in roots):
            content = gcd(*v)
            yield (tuple(i+1 for i,r in enumerate(roots) if dot(v,r,q)==0),
                   tuple(x//content for x in v))


if __name__ == '__main__':
    for q, roots in CHAMBERS:
        print('ideal vertices:', sorted(set(vertices(q,roots))))
        print('nonorthogonal pairs (i, j, <i,j>, norm product):',
              [(i+1,j+1,dot(a,b,q),dot(a,a,q)*dot(b,b,q))
               for (i,a),(j,b) in combinations(enumerate(roots),2) if dot(a,b,q)])
