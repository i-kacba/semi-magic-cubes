"""Third-order constant-velocity test, with polarization over F_101."""
from itertools import product, combinations
from math import prod
from jets import p, inv, pairs, sample, matrix4, monomials, reduce_rows

def mul(a,b,k):
    return sum(a[i]*b[k-i] for i in range(k+1))%p

def cube(a,k):
    return sum(a[i]*a[j]*a[k-i-j] for i in range(k+1) for j in range(k-i+1))%p

def on_sum_chart(v):
    return matrix4(v,0)

def on_cell_chart(v):
    return matrix4([0,*v[1:]],v[0])

def logs(roots,points,vectors,coordinate_derivative=on_sum_chart):
    order=len(vectors)
    coordinates=[coordinate_derivative(v) for v in vectors]
    c=[[r]+[0]*order for r in roots]
    for i,r in enumerate(roots):
        for k in range(1,order+1):
            c[i][k]=(coordinates[k-1][i]-cube(c[i],k))*inv(3*r*r)%p
    out=[]
    for line,pts in zip(pairs,points):
        coefficients=[[mul(c[i],c[j],k) for k in range(order+1)] for i,j in line]
        for point in pts:
            t0,z0=point[:2]
            turn=point[2] if len(point)==3 else 0
            a,b,d=coefficients[turn:]+coefficients[:turn]
            t=[t0]+[0]*order
            z=[z0]+[0]*order
            log=[0]*(order+1)
            for k in range(1,order+1):
                h=-(mul(a,t,k)+b[k]+mul(d,z,k))
                g=-(cube(t,k)+cube(z,k))*inv(3)%p
                det=inv(a[0]*z0*z0-d[0]*t0*t0)
                t[k]=(h*z0*z0-d[0]*g)*det%p
                z[k]=(a[0]*g-h*t0*t0)*det%p
                # d(t)/ds = z(s)^2 d(log)/ds.
                log[k]=(k*t[k]-sum(j*log[j]*mul(z,z,k-j) for j in range(1,k)))*inv(k*z0*z0)%p
            out.append(log[-1])
    return out

def ranks(roots,points,coordinate_derivative=on_sum_chart):
    def evaluate(vectors):
        return logs(roots,points,vectors,coordinate_derivative)
    e=[[int(i==j) for j in range(4)] for i in range(4)]
    A=list(zip(*[evaluate([v]) for v in e]))
    pivot=next(inds for inds in combinations(range(12),4) if reduce_rows([A[i] for i in inds],4)[0]==4)
    zero=[0]*4
    def correction(residues):
        return [r[-1] for r in reduce_rows([list(A[i])+[-residues[i]] for i in pivot],4)[1]]
    def jets(v):
        q=evaluate([v,zero])
        a=correction(q)
        residual_q=[(t+sum(y*z for y,z in zip(row,a)))%p for t,row in zip(q,A)]
        h=evaluate([v,a,zero])
        b=correction(h)
        residual_h=[(t+sum(y*z for y,z in zip(row,b)))%p for t,row in zip(h,A)]
        return residual_q,residual_h
    forms=[]
    for deg in (2,3):
        mons=monomials(deg)
        rows=[]
        for v in product(range(deg+1),repeat=4):
            if sum(v)!=deg:
                continue
            rows.append([prod(v[i] for i in m) for m in mons]+jets(v)[deg-2])
        rank,matrix=reduce_rows(rows,len(mons))
        assert rank==len(mons)
        forms += [(deg,list(q)) for q in zip(*[r[len(mons):] for r in matrix]) if any(q)]
    results=[]
    for degree in (3,4):
        mons=monomials(degree)
        rows=[]
        for deg,f in forms:
            for m in monomials(degree-deg):
                row=[0]*len(mons)
                for term,val in zip(monomials(deg),f):
                    row[mons.index(tuple(sorted(m+term)))]=val
                rows.append(row)
        rk,_=reduce_rows(rows,len(mons))
        results.append((degree,rk,len(mons)))
    return pivot,results

def build():
    x,roots,points=sample()
    pivot,results=ranks(roots,points)
    for degree,rk,n in results:
        print('degree, rank, columns',degree,rk,n)
    print('point',x,'pivot 0-based',pivot)
    assert results[-1]==(4,35,35)

if __name__=='__main__':
    build()
