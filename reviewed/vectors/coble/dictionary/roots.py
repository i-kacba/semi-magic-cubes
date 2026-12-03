"""Finite E6 checks in the 5-dimensional orthogonal representation over F_3."""
from collections import Counter
from itertools import combinations, product

def canon(v):
    v = tuple(x % 3 for x in v)
    return min(v, tuple(-x % 3 for x in v))

def dot(a, b):
    return (a[0]*b[0] - sum(x*y for x,y in zip(a[1:], b[1:]))) % 3

def rank(rows):
    basis = {}
    for row in rows:
        row = tuple(x % 3 for x in row)
        for i in range(len(row)):
            x = row[i]
            if x:
                if i not in basis:
                    basis[i] = tuple(x*y % 3 for y in row)
                    break
                row = tuple((y-x*z) % 3 for y,z in zip(row,basis[i]))
    return len(basis)

V = {canon(v) for v in product(range(3), repeat=5) if any(v)}
R = sorted(v for v in V if dot(v,v)==2)
C = sorted(v for v in V if dot(v,v)==0)
L = sorted(v for v in V if dot(v,v)==1)
assert (len(R), len(C), len(L)) == (36,40,45)
ORTH = [sum(1<<j for j,s in enumerate(R) if dot(r,s)==0) for r in R]
NONORTH = [((1<<36)-1) ^ (m|(1<<i)) for i,m in enumerate(ORTH)]

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def completion(i,j):
    a,b = R[i], R[j]
    scalar = dot(a,b)
    return R.index(canon(x-scalar*y for x,y in zip(a,b)))

cusps = []
for c in C:
    groups = {}
    for i,r in enumerate(R):
        if dot(r,c)==0:
            key = min(canon(x+k*y for x,y in zip(r,c)) for k in range(3))
            groups[key] = groups.get(key,0) | 1<<i
    blocks = tuple(groups.values())
    assert len(blocks)==3 and all(b.bit_count()==3 for b in blocks)
    assert all(ORTH[i] & b == b for a,b in combinations(blocks,2) for i in indices(a))
    cusps.append(blocks)
assert len({b for cusp in cusps for b in cusp})==120
a2_pairs = Counter((i,j) for cusp in cusps for block in cusp for i,j in combinations(indices(block),2))
assert a2_pairs == {(i,j):1 for i in range(36) for j in indices(NONORTH[i]) if i<j}
assert all((1<<completion(i,j)) & block for cusp in cusps for block in cusp
           for i,j in combinations(indices(block),2))

# Cross-fiber pairs are distinct and nonorthogonal. Their pencils must close
# under the third root of A2. Adjoin a root of any fiber,
# then propagate the completion condition in all three pairs of fibers.
def close(triple):
    a,b,c = triple
    while True:
        new = [a,b,c]
        for x,y,z in [(0,1,2),(0,2,1),(1,2,0)]:
            for i in indices(new[x]):
                if new[y] & ~NONORTH[i]:
                    return
                for j in indices(new[y]):
                    new[z] |= 1<<completion(i,j)
        if new == [a,b,c]:
            return (a,b,c)
        a,b,c = new

def valid(triple):
    a,b,c = triple
    for blocks in cusps:
        values = [tuple((b & f).bit_count() for b in blocks) for f in (a,b,c)]
        for x,y in combinations(values,2):
            if len({i-j for i,j in zip(x,y)}) != 1:
                return False
    return True

seen = set()
pending = {(1<<i,1<<j,1<<completion(i,j)) for i in range(36) for j in indices(NONORTH[i])}
while pending:
    p = pending.pop()
    if p in seen:
        continue
    seen.add(p)
    for j in (0,1,2):
        for i in range(36):
            if p[j] & (1<<i):
                continue
            q = close(tuple(mask | (1<<i) if j==k else mask for k,mask in enumerate(p)))
            if q is not None and q not in seen:
                pending.add(q)
valid_nets = {p for p in seen if valid(p)}
classical = set()
for l in L:
    fibers = set()
    for i,r in enumerate(R):
        if dot(l,r)==0:
            fibers.add((1<<i) | sum(1<<j for j,s in enumerate(R) if dot(l,s)==0 and dot(r,s)==0))
    assert len(fibers)==3 and all(f.bit_count()==4 for f in fibers)
    classical.update(t for t in product(fibers, repeat=3) if len(set(t))==3)
assert valid_nets==classical
print("Cusp-compatible ordered root triples:", Counter(a.bit_count() for a,b,c in valid_nets))

# Marked versus unmarked: make r explicit in the Picard lattice modulo 3.
labels = range(6)
triples = list(combinations(labels,3))
def red(h,e):
    return (h % 3, *((e[i]-e[4]) % 3 for i in (0,1,2,3)))
def eroot(h, subset):
    return (h, *[-int(i in subset) for i in labels])
def picdot(a,b):
    return a[0]*b[0]-sum(x*y for x,y in zip(a[1:],b[1:]))
rt = eroot(2, labels)
pair_labels = list(combinations(labels,2))
pairs = [(0,*[int(i==a)-int(i==b) for i in labels]) for a,b in pair_labels]
tr = [eroot(1,T) for T in triples]
allpic = [rt]+pairs+tr
# Projective rank-one endomorphisms are represented by symmetric squares,
# after multiplying on the right by the inverse Gram matrix.
mons = list(combinations(range(6),2)) + [(i,i) for i in range(6)]
# Coordinates h,e1,e2,e3,e4. e6 follows from sum zero, with e5=0.
mons = [(i,j) for i,j in mons if j<5]
def sym(v):
    return [v[i]*v[j] % 3 for i,j in mons]
rows = [sym(red(v[0],v[1:])) for v in allpic]
# In this basis G=diag(1,-(I+J)); I corresponds to G^{-1}.
identity = [(1 if i==j else 0) if not i or not j else (2*int(i==j)+2)%3 for i,j in mons]
assert rank(rows)==15
parts = [T for T in triples if 0 in T]
vectors = []
for T in parts[1:]:
    w = {T:1,parts[0]:-1}
    def coeff(U):
        return w.get(U if 0 in U else tuple(i for i in labels if i not in U),0)
    vals = [0]+[sum(k for U,k in w.items() if set(ab)<=set(U) or not set(ab)&set(U))
                for ab in pair_labels]+[coeff(U) for U in triples]
    vectors.append(vals)
    assert rank([r0+[v] for r0,v in zip(rows+[identity], vals+[0])])==15
assert rank(vectors)==9
print("Nine independent trope-ratio characters factor through projective level 3")

Rpic = [red(v[0],v[1:]) for v in allpic]
Gp = [[int(i==j) if not i or not j else -1-int(i==j) for j in range(5)] for i in range(5)]
def d2(v,w):
    return sum(v[i]*Gp[i][j]*w[j] for i,j in product(range(5),repeat=2)) % 3

parts_keep = parts[1:]
def part(T):
    return T if 0 in T else tuple(i for i in labels if i not in T)
def weights(v):
    W = dict.fromkeys(parts,0)
    if v in tr:
        W[part(triples[tr.index(v)])] = 1
    if v in pairs:
        ab = set(pair_labels[pairs.index(v)])
        for U in parts:
            W[U] = int(ab <= set(U) or not ab & set(U))
    return W
def char(v):
    W = weights(v)
    return [W[U]-W[parts_keep[0]] for U in parts_keep[1:]]

cuspranks = Counter()
for c in sorted({canon(v) for v in product(range(3),repeat=5) if any(v) and d2(v,v)==0}):
    fixed = d2(c,Rpic[0])==0
    incidence = [v for v,w in zip(allpic,Rpic) if d2(c,w)==0]
    image_rank = rank([char(v) for v in incidence])
    if fixed:
        cusp_tropes = {part(triples[tr.index(v)]) for v in incidence if v in tr}
        assert len(cusp_tropes)==1
        assert image_rank == (4 if parts[0] in cusp_tropes else 5)
    cuspranks[fixed,image_rank] += 1
print("Cusp ranks on marked group by fixed-under-r flag, rank:", dict(cuspranks))

# Pairs of boundary roots contributing to a sibling's tropes.
def tr_for(r):
    N = {i for i,v in enumerate(Rpic) if i!=r and d2(Rpic[r],v)}
    cell_pairs = {tuple(sorted((i, next(j for j,w in enumerate(Rpic)
              if canon(w)==canon(x+d2(Rpic[r],Rpic[i])*y for x,y in zip(Rpic[i],Rpic[r]))))))
                  for i in N}
    assert len(cell_pairs)==10 and {i for t in cell_pairs for i in t}==N
    return cell_pairs

orig = tr_for(0)
assert len(orig)==10
hist = Counter()
for r in range(1,36):
    sibling = tr_for(r)
    hist[(r<16,len(orig & sibling))] += 1
print("Sibling trope pairs literally shared:",dict(hist))


def reflect(v,r):
    return tuple(x+picdot(v,r)*y for x,y in zip(v,r))

def root_index(v):
    return next(i for i,s in enumerate(allpic) if v==s or tuple(-x for x in v)==s)

def sibling_words():
    """Indexed by the destination root of r."""
    words = {0: ()}
    for i, alpha in enumerate(allpic[1:], 1):
        for j, beta in enumerate(allpic[1:], 1):
            words.setdefault(root_index(reflect(reflect(rt,alpha),beta)), (i,j))
        words[root_index(reflect(rt,alpha))] = (i,)
    words[0] = ()
    assert len(words)==36
    return words

def translate_vals(vals,word):
    new = [0]*36
    for v,val in zip(allpic,vals):
        for i in word:
            v = reflect(v,allpic[i])
        new[root_index(v)]=val
    return new

original_cells = list(map(list,zip(*(char(v) for v in allpic))))
all_tropes = [[weights(v)[T]-weights(v)[parts[0]] for v in allpic] for T in parts[1:]]
shared = Counter()
for r,word in sibling_words().items():
    if r==0:
        continue
    sibling = [translate_vals(x,word) for x in all_tropes]
    common = 17-rank(original_cells+sibling)
    single = 0
    for i,j in combinations(range(10),2):
        a,b = ([0]*36 if t==0 else sibling[t-1] for t in (i,j))
        single += rank(original_cells+[[x-y for x,y in zip(a,b)]])==8
    shared[(r<16,common,single)] += 1
print("Siblings by orthogonal flag, dimension of shared monomial classes, inherited individual ratios:",dict(shared))

# Coefficients and rational constants for inherited sibling ratio classes.
def refl_pt(points,i):
    from dictionary import transform
    if i>=16:
        return transform(points, triples[i-16])
    if i==0:
        raise RuntimeError("The chosen two-reflection words avoid the conic reflection")
    a,b = pair_labels[i-1]
    result = list(points)
    result[a],result[b] = result[b],result[a]
    return result

def coordinates(vec,basis):
    rows = [list(row) + [entry] for row,entry in zip(zip(*basis),vec)]
    for i in range(len(basis)):
        j = next(j for j in range(i,len(rows)) if rows[j][i]%3)
        rows[i],rows[j] = rows[j],rows[i]
        rows[i] = [rows[i][i]*x%3 for x in rows[i]]
        for k,r in enumerate(rows):
            if k!=i:
                rows[k] = [(x-r[i]*y)%3 for x,y in zip(r,rows[i])]
    if any(row[-1] for row in rows[len(basis):]):
        return None
    return [row[-1] for row in rows[:len(basis)]]

if __name__=="__main__":
    from dictionary import FRAME, Q, cbrt, tropes
    from math import prod
    points = FRAME+[(Q(1),Q(2),Q(5)), (Q(1),Q(3),Q(7))]
    vals = tropes(points)
    ratios = [v/vals[1] for v in vals[2:]]
    counts = Counter()
    for r,word in sibling_words().items():
        if r==0:
            continue
        p = points
        for i in reversed(word):
            p = refl_pt(p,i)
        y = tropes(p)
        sb = [[0]*36]+[translate_vals(x,word) for x in all_tropes]
        certified = []
        for i,j in combinations(range(10),2):
            exponents = coordinates([x-z for x,z in zip(sb[i],sb[j])],original_cells)
            if exponents is None:
                continue
            v = y[i]/y[j]/prod(a**n for a,n in zip(ratios,exponents))
            assert cbrt(v.numerator) and cbrt(v.denominator)
            certified.append((i,j))
        counts[len(certified)] += 1
    print("Rational constants checked for inherited individual ratios:",dict(counts))

# All forty Matsumoto–Terasoma covariants after taking ratios.
coble_covariants = [[int(v==rt) + weights(v)[T] + int(v in pairs) for v in allpic] for T in parts]
# For D_r, weights(v)=0; for D_pair the conic determinant has a simple zero.
for m in range(5):
    for k,l in combinations([a for a in range(5) if a!=m],2):
        i,j = [a for a in range(5) if a not in (k,l,m)]
        six = [set(T) for T in [(i,k,l),(j,k,l),(k,m,5),(l,m,5),(m,i,j),(5,i,j)]]
        a = [0]+[sum(set(ab)<=T for T in six) for ab in pair_labels]+[int(set(U) in six) for U in triples]
        coble_covariants.append(a)
assert len(coble_covariants)==40
coble_characters = [[a-b for a,b in zip(C,coble_covariants[0])] for C in coble_covariants[1:]]
assert rank(coble_characters)==14
print("Span of the forty-covariant ratio characters:",rank(coble_characters))
for vals in coble_characters:
    assert rank([r0+[v] for r0,v in zip(rows+[identity], vals+[0])])==15
