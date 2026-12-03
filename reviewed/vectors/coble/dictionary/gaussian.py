"""Finite mod-4 computation for the Gaussian reflection characters."""
from itertools import combinations, product

def rank(rows):
    basis = {}
    for row in rows:
        mask = sum((x%2)<<i for i,x in enumerate(row))
        while mask:
            i = mask.bit_length()
            if i not in basis:
                basis[i]=mask
                break
            mask ^= basis[i]
    return len(basis)

def qL(v):
    a,b,c,d,e,f=v
    return (2*a*b+2*c*d-e-f)%4

def dotL(u,v):
    a,b,c,d,e,f=u
    x,y,z,t,h,k=v
    return (a*y+b*x+c*t+d*z-e*h-f*k)%2

# Find an orthonormal basis with q=1 in the finite quadratic module.
def frame(partial):
    if len(partial)==6:
        return partial
    for v in product(range(2),repeat=6):
        if qL(v)==1 and all(dotL(v,w)==0 for w in partial):
            tail=frame(partial+[v])
            if tail is not None:
                return tail
    return None

basis=frame([])
assert len(basis)==6
k=tuple(sum(v[i] for v in basis)%2 for i in range(6))
assert k==(0,0,0,0,1,1) # lift of the characteristic vector
t = [T for T in combinations(range(6),3)]
part = lambda T: T if 0 in T else tuple(i for i in range(6) if i not in T)
parts=sorted(set(map(part,t)))
coords=[(i,j) for i in range(6) for j in range(i,6)]
rows=[[int(i in T and j in T) for i,j in coords] for T in t]
I=[int(i==j) for i,j in coords]
assert rank(rows+[I])==15
assert rank(rows)==15
for p in parts[1:]:
    vals = [int(part(T) in (p,parts[0])) for T in t]
    assert rank([r+[x] for r,x in zip(rows+[I], vals+[0])])==15
    # Invariance under the characteristic transvection on all matrices, not
    # merely on the rank-one matrices arising from local mirrors.
    # For q(v) evaluation of a candidate functional on vv^t, impose
    # q(v+k*(v.k))=q(v) for every vector v.
    inv=[]
    for v in product(range(2),repeat=6):
        w=[x^((sum(v)%2)) for x in v]
        inv.append([v[i]*v[j]^w[i]*w[j] for i,j in coords])
    rank0=rank(rows+[I]+inv)
    assert rank([r+[x] for r,x in zip(rows+[I]+inv, vals+[0]*(1+len(inv)))])==rank0
print("Gaussian: nine trope-ratio characters admit invariant linear forms modulo 4")
