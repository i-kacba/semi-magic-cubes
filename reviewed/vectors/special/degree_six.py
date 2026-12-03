"""Exact colour-assignment census for real elliptic degree-six value curves."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

perms = list(permutations(range(3)))
grid_maps = {tuple(3*i+j for i in p for j in q) for p in perms for q in perms}
grid_maps |= {tuple(3*(i%3)+i//3 for i in g) for g in grid_maps}
rectangles = [(3*i+j,3*i+l,3*k+j,3*k+l) for i,k in combinations(range(3),2) for j,l in combinations(range(3),2)]
colours = ((1,0),(0,1),(-1,-1))


def kernel(rows):
    rows = [[Fraction(x) for x in row] for row in rows]
    pivots = []
    for j in range(9):
        n = len(pivots)
        k = next((k for k in range(n,len(rows)) if rows[k][j]),None)
        if k is None:
            continue
        rows[k], rows[n] = rows[n], rows[k]
        rows[n] = [v/rows[n][j] for v in rows[n]]
        for k,r in enumerate(rows):
            if k != n and r[j]:
                rows[k] = [u-r[j]*v for u,v in zip(r,rows[n])]
        pivots.append(j)
    free = [j for j in range(9) if j not in pivots]
    basis = []
    for j in free:
        v=[Fraction(int(i==j)) for i in range(9)]
        for i,k in enumerate(pivots):
            v[k]=-rows[i][j]
        basis.append(v)
    return basis


def classify():
    seen=set()
    counts=Counter()
    profiles=[]
    for mask in product(range(3),repeat=9):
        if mask in seen or len(set(mask))==1:
            continue
        orbit={tuple(m[mask[i]] for i in g) for m in perms for g in grid_maps}
        seen.update(orbit)
        if any(len({mask[i] for i in rect})==1 for rect in rectangles):
            counts['mono']+=1
            continue
        rows=[]
        for rect in rectangles:
            for z in range(2):
                v=[0]*9
                for sign,i in zip((1,-1,-1,1),rect):
                    v[i]=sign*colours[mask[i]][z]
                rows.append(v)
        b=kernel(rows)
        if not b or any(all(v[j]==0 for v in b) for j in range(9)):
            counts['zero']+=1
            continue
        counts['live',len(b)]+=1
        profiles.append((mask,b,len(orbit)))
    return counts,profiles


if __name__=='__main__':
    counts,profiles=classify()
    print(counts)
    for m,b,k in profiles:
        print(''.join(map(str,m)),k,len(b),[tuple(map(str,v)) for v in b])
