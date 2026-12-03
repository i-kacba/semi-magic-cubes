from itertools import combinations

from check import prime


class Quadratic:
    def __init__(self, a, b=0, *, u=0, v=2):
        self.a, self.b, self.u, self.v = a, b, u, v

    def make(self, a, b):
        return Quadratic(a, b, u=self.u, v=self.v)

    def pair(self, other):
        return (other.a, other.b) if isinstance(other, Quadratic) else (other, 0)

    def __add__(self, other):
        a, b = self.pair(other)
        return self.make(self.a+a, self.b+b)

    __radd__ = __add__

    def __neg__(self):
        return self.make(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        a,b = self.pair(other)
        return self.make(self.a*a + self.v*self.b*b, self.a*b + self.b*a + self.u*self.b*b)

    __rmul__ = __mul__

    def __eq__(self, other):
        return (self.a, self.b) == self.pair(other)

    def __hash__(self):
        return hash((self.a, self.b)) if self.b else hash(self.a)

    def cube(self):
        return self*self*self

    def __repr__(self):
        return str((self.a,self.b))


def invariants(P, Q):
    S = sum(P)-sum(Q)
    B = sum(a*b for a,b in combinations(P,2))-sum(a*b for a,b in combinations(Q,2))
    E = P[0]*P[1]*P[2]-Q[0]*Q[1]*Q[2]
    return S,B,E


def additive(M):
    G = [[M[(1+i+2*j)%3][(i+j)%3] for j in range(3)] for i in range(3)]
    P = [r[0] for r in G]
    Q = [G[0][0]-t for t in G[0]]
    assert all(G[i][j] == P[i]-Q[j] for i in range(3) for j in range(3))
    return P,Q


def affine_rank(rows, size):
    B = []
    for row in rows:
        r = row[:]
        for i,b in B:
            r = [(x-r[i]*y)%3 for x,y in zip(r,b)]
        if any(r):
            i = next(i for i,x in enumerate(r) if x)
            B.append((i, [(r[i]*x)%3 for x in r]))
        if len(B) == size:
            break
    return len(B)


def eisenstein():
    w = Quadratic(0,1,u=-1,v=-1)
    roots = [[w*0-10, -2+2*w, 2-2*w], [4-4*w, -7+w, -8+w],
             [-4+4*w, 1-8*w, 1-7*w]]
    M = [[t.cube() for t in row] for row in roots]
    assert all(sum(row) == -1000 for row in M)
    assert all(sum(row) == -1000 for row in zip(*M))
    assert len({t for row in M for t in row}) == 9
    P,Q = [0,297-216*w,513+216*w], [1000,489+168*w,321-168*w]
    assert {p-q for p in P for q in Q} == {t for row in M for t in row}
    S,B,E = invariants(P,Q)
    D = B*B-4*S*E
    assert (S,B,E,D) == (-1000,-796176,-185193000,-106875777024)
    D = D.a
    mu = [2*S*t-B for t in P+Q]
    examples = []
    for p in range(7, 500, 6):
        if not prime(p) or D%p == 0:
            continue
        ww = [k for k in range(p) if (k*k+k+1)%p == 0]
        dd = [k for k in range(p) if (k*k-D)%p == 0]
        for z in ww:
            for d in dd:
                u = [(m-d) if isinstance(m,int) else m.a+m.b*z-d for m in mu]
                if any(a%p == 0 for a in u):
                    continue
                powers = [pow(z,i,p) for i in range(3)]
                symbols = [powers.index(pow(a,(p-1)//3,p)) for a in u]
                differences = [(a-symbols[0])%3 for a in symbols[1:]]
                assert sum(symbols[:3])%3 == sum(symbols[3:])%3
                examples.append((p,z,d,differences+[(p-1)//3%3]))
    selected = []
    for example in examples:
        if affine_rank([r[3] for r in selected+[example]],5) > len(selected):
            selected.append(example)
    assert len(selected) == 5
    assert affine_rank([[r[3][i] for i in (0,2,3)] for r in selected],3) == 3
    signatures = list(zip(*[[0]+r[3][:-1] for r in selected]))
    assert len(set(signatures)) == 6
    cyclotomic = tuple(r[3][-1] for r in selected)
    assert all(tuple((s-t)%3 for s,t in zip(a,b)) not in
               {cyclotomic, tuple(-x%3 for x in cyclotomic)}
               for a,b in combinations(signatures,2))
    print("Eisenstein invariants S,E2,E3,D:", S,B,E,D)
    print("Eisenstein affine rank 4 with independent [omega] (p,omega,sqrt(D), 6 symbols):", selected)


def sqrt_two():
    x = [Quadratic(18,17), Quadratic(18,-17), Quadratic(-42)]
    X = [t.cube() for t in x]
    y = [x[i]*(X[(i+1)%3]-X[(i+2)%3]) for i in range(3)]
    M = [[(a*b).cube() for b in y] for a in x]
    assert all(sum(row) == 0 for row in M)
    assert all(sum(row) == 0 for row in zip(*M))
    assert len({t for row in M for t in row}) == 9
    P,Q = additive(M)
    S,B,E = invariants(P,Q)
    assert S == B == 0 and E != 0
    print("Quadratic real invariants S,E2,E3:", S,B,E)


if __name__ == "__main__":
    eisenstein()
    sqrt_two()
