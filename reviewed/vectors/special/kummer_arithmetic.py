"""Give a diagonal or cyclic cubic and the constants defining each root component."""
import sys
from itertools import product
from kummer_incidence import split_input, P, Z
from kummer_models import PERMS
from kummer_fields import encode


def coordinates(v, basis):
    for weights in product(range(3), repeat=len(basis)):
        if all((t - sum(w*b[j] for w, b in zip(weights, basis))) % 3 == 0
               for j, t in enumerate(v)):
            return weights
    return None


def power_product(constants, weights):
    v = P(1)
    for c, w in zip(constants, weights):
        v *= c**w
    return v


def rational_key(forms):
    # The six source changes preserving the three individually marked directions as a set.
    sources = ((1,0,0,1), (0,1,1,0), (-1,1,0,1), (1,0,1,-1),
               (0,1,-1,1), (1,-1,1,0))
    keys = []
    for a,b,c,d in sources:
        forms1 = []
        for v in forms:
            n = len(v)-1
            g = sum(q*(a*Z+b)**i*(c*Z+d)**(n-i) for i,q in enumerate(v))
            forms1.append(tuple(g.polcoef(j,Z) for j in range(n+1)))
        for perm in PERMS:
            coeff = [s for i in perm for s in forms1[i]]
            scale = next(s for s in coeff if s)
            keys.append(tuple(str(s/scale) for s in coeff))
    return min(keys)


def record(info, A, Q, H):
    i,p,d,k,r = info
    if r == 1:
        assert all(len(set(q[0])) == 1 for q in Q)
        exp = [(q[0][0],) for q in Q]
    else:
        assert k == 0
        exp = [(q[0][0],q[0][2]) for q in Q]  # T and T-U on U=1
    diffs = [tuple((a-b)%3 for a,b in zip(w,exp[0])) for w in exp]
    basis, ids = [], []
    for j,w in enumerate(diffs):
        if coordinates(w,basis) is None:
            basis.append(w)
            ids.append(j)
    assert len(basis) == r
    constants = [a/A[0] for a in A[:9]]
    cs = [constants[j] for j in ids]
    unit = [power_product(cs,coordinates(tuple(int(m==n) for m in range(r)),basis))
            for n in range(r)]
    kappas = []
    for j,w in enumerate(diffs):
        if j and j not in ids:
            kappas.append((j,constants[j]/power_product(cs,coordinates(w,basis))))
    if r == 1:
        g = P.Polrev(H,Z)*unit[0]
        coeff = [g.polcoef(j,Z) for j in range(4)]
        h0,h1,h2,h3 = coeff
        disc = h1*h1*h2*h2-4*h0*h2**3-4*h3*h1**3-27*h0*h0*h3*h3+18*h0*h1*h2*h3
        jac = 16*disc
    else:
        jac = -432/power_product(unit,(2,2))
    assert jac != 0
    return ids, unit, kappas, jac


if __name__ == '__main__':
    rational = {}
    branches = {}
    with open(sys.argv[3]) as models:
        for row in map(str.split, models):
            if row[0] == "framed":
                branches[int(row[1])] = [P.Mod(P(t), P(row[6])) for t in row[7:11]]
    print('# ID p D kind r | K polynomial | basis cell indices | a or A,B | Jacobian constant | i:kappa_i')
    for info,f,A,Q,F,h in split_input():
        ids,unit,kappas,jac = record(info,A,Q,branches.get(info[0]))
        if f.poldegree()==1:
            d=info[2]
            key=rational_key(F)
            assert rational.setdefault(d,key)==key
            if d in (5,10,13):
                assert all(P.ispower(c,3) for c in A[:9])
            else:
                assert d==3 and any(not P.ispower(c,3) for _,c in kappas)
        print(*info,'|',encode(f),'|',*ids,'|',*(encode(v) for v in unit),
              '|',encode(jac),'|',*(f'{i}:{encode(c)}' for i,c in kappas),flush=True)
    assert set(rational)=={3,5,10,13}
