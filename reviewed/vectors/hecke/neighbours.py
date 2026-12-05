"""Finite first congruence layer in the Picard coordinates of dictionary/roots.py."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

labels = range(6)
triples = list(combinations(labels, 3))
parts = [t for t in triples if 0 in t]
pairs = list(combinations(labels, 2))
mons = list(combinations_with_replacement(range(5), 2))
gram = [[int(i == j) if i*j == 0 else -1-int(i == j)
         for j in range(5)] for i in range(5)]
def pairing(v, w):
    return sum(a*b*g for a,row in zip(v,gram) for b,g in zip(w,row)) % 3
def canon(v):
    v = tuple(a % 3 for a in v)
    return min(v, tuple(-a % 3 for a in v))
def basis(rows):
    pivots = {}
    for row in rows:
        row = list(row)
        for i,v in sorted(pivots.items()):
            k = row[i] % 3
            row = [(a-k*b) % 3 for a,b in zip(row,v)]
        i = next((i for i,a in enumerate(row) if a % 3),None)
        if i is not None:
            pivots[i] = [row[i]*a % 3 for a in row]
    return pivots
def kernel(rows,n):
    pivots = basis(rows)
    ans = []
    for j in range(n):
        if j in pivots:
            continue
        v = [int(i == j) for i in range(n)]
        for i,row in sorted(pivots.items(),reverse=True):
            v[i] = -sum(a*b for a,b in zip(v,row)) % 3
        ans.append(v)
    return ans
def rank(rows):
    return len(basis(rows))
def red(h, xs):
    return (h, *((xs[i]-xs[4]) % 3 for i in range(4)))
r = (2,0,0,0,0)
def triple_root(t):
    return red(1, [-int(i in t) for i in labels])
roots = [r] + [red(0,[int(i == a)-int(i == b) for i in labels]) for a,b in pairs] + list(map(triple_root,triples))
def weights(i):
    if i == 0:
        return [0]*10
    if i <= len(pairs):
        ab = set(pairs[i-1])
        return [int(ab <= set(t) or ab.isdisjoint(t)) for t in parts]
    u = set(triples[i-16])
    return [int(u == set(t) or u.isdisjoint(t)) for t in parts]
W = list(map(weights,range(36)))
characters = [[w[j]-w[1] for w in W] for j in range(2,10)]
coeffs = kernel(characters,36)
def A_times(a,e):
    return tuple(sum(t*pairing(v,e)*v[i] for t,v in zip(a,roots))%3 for i in range(5))
V = {canon(v) for v in product(range(3),repeat=5) if any(v)}
cusps = sorted(c for c in V if pairing(c,c) == 0)
by_trope = [canon((0,*triple_root(t)[1:])) for t in parts]
assert len(cusps) == 40 and len(set(by_trope)) == 10
for i,e in enumerate(by_trope):
    assert [pairing(e,v)**2%3 for v in roots] == [(sum(w)-w[i])%3 for w in W]

def image(e):
    images = [A_times(a,e) for a in coeffs]
    return list(basis(images).values())
def line_data(e):
    im = image(e)
    ev = [pairing(x,e) for x in im]
    restricted = kernel([ev],len(im))
    tangent = [tuple(sum(a*x[j] for a,x in zip(u,im))%3 for j in range(5)) for u in restricted]
    return int(any(ev)), rank(tangent+[e])-1
def plane_data(u,v):
    # Three choices of independent symmetric coefficients on the plane.
    cols = []
    for a in coeffs:
        au,av = A_times(a,u),A_times(a,v)
        cols.append((pairing(u,au),pairing(v,au),pairing(v,av)))
    return rank(cols)
def run():
    assert rank(characters) == 8
    print("Line directions by type, translation rank, residual target rank")
    hist = Counter()
    for e in cusps:
        typ = "S" if e == by_trope[0] else "cell" if e in by_trope else "other"
        hist[typ,*line_data(e)] += 1
    assert hist == {("S",0,1):1,("cell",1,1):9,("other",1,3):30}
    print(dict(hist))
    seen = set()
    for u,v in combinations(cusps,2):
        if pairing(u,v):
            continue
        plane = tuple(sorted({canon(tuple(a*x+b*y for x,y in zip(u,v))) for a,b in ((1,0),(0,1),(1,1),(1,-1))}))
        seen.add(plane)
    print("Plane directions by reflection stability, contains omitted line, translation rank")
    planes = Counter((all(not pairing(x,r) for x in P), by_trope[0] in P, plane_data(*P[:2])) for P in seen)
    assert planes == {(False,True,2):4,(False,False,3):36}
    print(dict(planes))
    assert len(seen) == 40
    print("Omitted-line image of the marked kernel",image(by_trope[0]))
    assert rank(image(by_trope[0])+[r,by_trope[0]])==2

if __name__ == "__main__":
    run()
