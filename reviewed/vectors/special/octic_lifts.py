"""First lift of the two extra octic residue orbits at five."""
from collapsed_product import mul, rref
from good_lifts import rectangles

EXTRA={
7: (3780,202220,991456,369940,297875,999831,662197,663322,1680214),
8: (79106,114731,941874,357445,380245,938137,538130,539555,1950762),
}
def test(ids,p=5,d=8):
    a=[[n//p**j%p for j in range(d+1)] for n in ids]
    f=rectangles([mul(q,mul(q,q)) for q in a])
    assert not any(t%p for t in f)
    col=[]
    for i,q in enumerate(a):
        s=[3*t for t in mul(q,q)]
        for k in range(d+1):
            t=[[0]*(3*d+1) for _ in a]
            t[i][k:k+len(s)]=s
            col.append(rectangles(t))
    rhs=[-t//p for t in f]
    rank=len(col)-len(rref(col,[0]*len(f),p)[1])
    z=rref(col,rhs,p)
    return rank,z is not None


def next_digits(ids,p=5,d=8,return_quadrics=False):
    from itertools import combinations, product
    a=[[n//p**j%p for j in range(d+1)] for n in ids]
    def equations(a):
        return rectangles([mul(q,mul(q,q)) for q in a])
    def flat(a):return sum(a,[])
    def blocks(v):return [v[i:i+d+1] for i in range(0,len(v),d+1)]
    f=equations(a)
    directions=[flat(a),flat([[j*x for j,x in enumerate(q)] for q in a]),
                flat([[j*q[j] for j in range(1,d+1)]+[0] for q in a]),
                flat([[0]+[(d-j)*q[j] for j in range(d)] for q in a])]
    fixed=[]
    for i in range(9*(d+1)):
        ix=fixed+[i]
        if len(rref([[v[j] for j in ix] for v in directions],[0]*len(ix),p)[1])<4-len(fixed):
            fixed.append(i)
        if len(fixed)==4:break
    assert len(fixed)==4
    active=[i for i in range(9*(d+1)) if i not in fixed]
    J=[]
    for n in active:
        j,k=divmod(n,d+1)
        s=[3*t for t in mul(a[j],a[j])]
        v=[[0]*(3*d+1) for _ in a];v[j][k:k+len(s)]=s
        J.append(rectangles(v))
    base,ker=rref(J,[-t//p for t in f],p)
    left=rref(list(zip(*J)),[0]*len(J),p)[1]
    def add(x,y,t=1):return [v+t*w for v,w in zip(x,y)]
    def obstruction(c):
        v=base[:]
        for x,w in zip(c,ker):v=add(v,w,x)
        z=flat(a)
        for i,k in enumerate(active):z[k]+=p*v[i]
        value=equations(blocks(z))
        assert not any(t%(p*p) for t in value)
        return [sum(t//(p*p)*b for t,b in zip(value,row))%p for row in left]
    n=len(ker); zero=[0]*n
    const=obstruction(zero)
    vec={}
    for i in range(n):
        pos=zero[:];pos[i]=1;neg=zero[:];neg[i]=-1
        u,w=obstruction(pos),obstruction(neg)
        vec[i]=[pow(2,-1,p)*(x-y)%p for x,y in zip(u,w)]
        vec[i,i]=[(x-z-y)%p for x,z,y in zip(u,const,vec[i])]
    for i,j in combinations(range(n),2):
        c=zero[:];c[i]=c[j]=1
        v=obstruction(c)
        for part in [const,vec[i],vec[j],vec[i,i],vec[j,j]]:v=add(v,part,-1)
        vec[i,j]=[x%p for x in v]
    if return_quadrics:
        coeffs={(0,0):const}
        for i in range(n):
            coeffs[0,i+1]=vec[i]
            for j in range(i,n):coeffs[i+1,j+1]=vec[i,j]
        return n+1,coeffs
    sol=[]
    for c in product(range(p),repeat=n):
        val=const[:]
        for k,w in vec.items():val=add(val,w,c[k] if isinstance(k,int) else c[k[0]]*c[k[1]])
        if not any(t%p for t in val):sol.append(c)
    print('gauge coordinates',fixed,'free digits',n,'classes mod',p**2,'admitting mod',p**3,len(sol))
    return sol
if __name__=='__main__':
    import sys
    from good_lifts import model,lift_model
    assert test(EXTRA[7])==(77,False)
    assert test(EXTRA[8])==(72,True)
    assert not next_digits(EXTRA[8])
    if len(sys.argv)>1:
        counts={5:0,7:0,8:0}
        for line in open(sys.argv[1]):
            if not line.startswith('orbit 5 '):continue
            left,right=line.split(':')
            rank=int(left.split()[-1])
            ids=tuple(map(int,right.split()))
            counts[rank]+=1
            if rank in EXTRA:
                assert ids==EXTRA[rank]
                continue
            forms=[[n//5**j%5 for j in range(9)] for n in ids]
            label,rows,k=model(5,forms,rank)
            assert label=='original'
            lift_model(label,rows,k,5)
        assert counts=={5:7,7:1,8:1}
        print('All seven cover representatives verified modulo 5^8.')
