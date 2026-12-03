"""Finite-field certificate for the second fundamental form of the six-line map."""
from itertools import combinations, combinations_with_replacement
from random import Random

p = 101
def inv(a):
    return pow(a % p, -1, p)

def matrix4(x, S):
    a,b,c,d=x
    return [a,b,S-a-b,c,d,S-c-d,S-a-c,S-b-d,a+b+c+d-S]

pairs = []
for transpose in (False, True):
    def pos(i,j):
        return 3*j+i if transpose else 3*i+j
    for i,k in combinations(range(3),2):
        pairs.append([(pos(i,j),pos(k,j)) for j in range(3)])

def sample():
    random=Random(702)
    for attempt in range(10000):
        x=[random.randrange(p) for _ in range(4)]
        cells=[v%p for v in matrix4(x,1)]
        if 0 in cells or len(set(cells))<9:
            continue
        roots=[pow(a,67,p) for a in cells]
        assert all(r**3%p==c for r,c in zip(roots,cells))
        points=[]
        for line in pairs:
            a,b,c=[roots[i]*roots[j]%p for i,j in line]
            coords=[(t,-(a*t+b)*inv(c)%p) for t in range(p)]
            coords=[(t,z) for t,z in coords if (t**3+1+z**3)%p==0]
            if len(coords)!=3 or any(t*z%p==0 for t,z in coords):
                break
            points.append(coords[:2])
        if len(points)==6:
            return x,roots,points
    raise AssertionError('no split sample')

def diff(roots,points,v):
    deriv=[h*inv(3*r*r)%p for h,r in zip(matrix4(v,0),roots)]
    second=[-2*d*d*inv(r)%p for d,r in zip(deriv,roots)]
    out=[]
    for line,pts in zip(pairs,points):
        a,b,c=[roots[i]*roots[j]%p for i,j in line]
        da,db,dc=[(deriv[i]*roots[j]+roots[i]*deriv[j])%p for i,j in line]
        dda,ddb,ddc=[(second[i]*roots[j]+2*deriv[i]*deriv[j]+roots[i]*second[j])%p for i,j in line]
        for t,z in pts:
            det=inv(a*z*z-c*t*t)
            rhs=-(da*t+db+dc*z)
            dt=rhs*z*z*det%p
            dz=-rhs*t*t*det%p
            rhs1=-(dda*t+ddb+ddc*z+2*da*dt+2*dc*dz)
            rhs2=-2*(t*dt*dt+z*dz*dz)
            ddt=(rhs1*z*z-c*rhs2)*det%p
            out.append((dt*inv(z*z)%p, (ddt*z-2*dt*dz)*inv(z**3)%p))
    return out

def reduce_rows(rows, ncols):
    rows=[[a%p for a in row] for row in rows]
    rank=0
    for col in range(ncols):
        k=next((k for k in range(rank,len(rows)) if rows[k][col]),None)
        if k is None:
            continue
        rows[k],rows[rank]=rows[rank],rows[k]
        lead=inv(rows[rank][col])
        rows[rank]=[a*lead%p for a in rows[rank]]
        for i,row in enumerate(rows):
            if i!=rank and row[col]:
                rows[i]=[(a-row[col]*b)%p for a,b in zip(row,rows[rank])]
        rank+=1
    return rank,rows

def monomials(degree):
    return list(combinations_with_replacement(range(4),degree))

def certificate():
    x,roots,points=sample()
    e=[[int(i==j) for j in range(4)] for i in range(4)]
    along=[diff(roots,points,v) for v in e]
    coefficients=[]
    for i,j in monomials(2):
        if i==j:
            coefficients.append([a[1] for a in along[i]])
        else:
            mixed=diff(roots,points,[u+v for u,v in zip(e[i],e[j])])
            coefficients.append([(m[1]-a[1]-b[1])%p for m,a,b in zip(mixed,along[i],along[j])])
    rows=[list(r) for r in zip(*([[u[0] for u in vals] for vals in along]+coefficients))]
    rank,reduced=reduce_rows(rows,4)
    print('prime, coordinates, roots',p,x,roots)
    print('tangent rank',rank)
    assert rank==4
    quadrics=[row[4:] for row in reduced[4:]]
    for degree in (2,3,4,5):
        mons=monomials(degree)
        multiples=[]
        for q in quadrics:
            for mon in monomials(degree-2):
                row=[0]*len(mons)
                for coeff,term in zip(q,monomials(2)):
                    row[mons.index(tuple(sorted(mon+term)))]=coeff
                multiples.append(row)
        rk,_=reduce_rows(multiples,len(mons))
        print('degree, Macaulay rank, columns',degree,rk,len(mons))
        if rk==len(mons):
            return
    assert rk == 52  # Second order alone leaves projective directions at this point.

if __name__=='__main__':
    certificate()
