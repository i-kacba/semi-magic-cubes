"""Construct an algebraic lift for every orbit and check its deformation tests.

Read stdout of good_prime.cpp for one or both primes on stdin. The base-p
digits here use the opposite source chart (interchanging x and y), which
preserves the section identities, ranks and obstruction.
"""
import sys
from collections import Counter
from itertools import permutations
from collapsed_product import lin,mul,rref

RECT=[(0,j,3*i,3*i+j) for i in (1,2) for j in (1,2)]


def rectangles(forms):
    return sum((lin((1,forms[a]),(-1,forms[b]),(-1,forms[c]),(1,forms[d]))
                for a,b,c,d in RECT),[])


def model(p,a,rank):
    inv3=pow(3,-1,p)
    sqrt3=[j for j in range(p) if j*j%p==3]
    def zero(q):return not any(x%p for x in q)
    for r in permutations(range(3)):
        for tr in (False,True):
            rows=[[a[3*j+i if tr else 3*i+j] for j in range(3)] for i in r]
            top,mid,low=rows
            s=[sum(col)*inv3%p for col in zip(*mid)]
            t=[lin((1,m),(-1,s)) for m in mid]
            s2=mul(s,s)
            if not zero(lin((1,mul(t[0],t[1])),(1,mul(t[1],t[2])),(1,mul(t[2],t[0])),(-3,s2))):continue
            classic=all(zero(lin((1,low[j]),(-1,s),(1,t[j]))) for j in range(3))
            for k in [0]+sqrt3:
                mixed=k and all(zero(lin((k,low[j]),(k,s),(-1,t[(j+1)%3]),(1,t[(j-1)%3]))) for j in range(3))
                if rank==5 and (classic or mixed) and all(zero(lin((1,mul(s,q)),(-1,mul(y,y)),(-2,s2))) for q,y in zip(top,t)):
                    return ('original' if classic else 'mixed'),rows,k
                if rank==3 and mixed and all(zero(lin((1,q),(1,u),(2,s))) for q,u in zip(top,low)):
                    return 'double cover of conic',rows,k
    raise ValueError('unrecognized residue model')


def square_root_lift(value, residue, p, digits):
    root=residue
    modulus=p
    for _ in range(1,digits):
        error=(root*root-value)//modulus
        root+=modulus*((-error*pow(2*root,-1,p))%p)
        modulus*=p
    assert (root*root-value)%modulus==0
    return root


def lift_model(label,rows,sqrt3,p,digits=8):
    """Lift the pencil coordinates of this representative as ordinary integers."""
    modulus=p**digits
    root=next(r for r in range(p) if (r*r+6)%p==0)
    a=square_root_lift(-6,root,p,digits)-1
    mid=rows[1]
    s=[sum(col)*pow(3,-1,p)%p for col in zip(*mid)]
    y=[lin((1,m),(-1,s)) for m in mid]
    direction0=lin((1,y[0]),(-a,s))
    direction1=lin((1,y[1]),(-2,s))
    # Remove the common divisor by solving direction1*h = direction0*k.
    image_degree=2 if label=='double cover of conic' else 4
    degree,remainder=divmod(len(s)-1,image_degree)
    assert degree>0 and remainder==0
    columns=[]
    for sign,q in [(1,direction1),(-1,direction0)]:
        for i in range(degree+1):
            columns.append([0]*i+[sign*c for c in q]+[0]*(degree-i))
    _,basis=rref(columns,[0]*(len(s)+degree),p)
    assert len(basis)==1
    h=basis[0][:degree+1]
    k=basis[0][degree+1:]

    D=lin((1,mul(h,h)),(1,mul(h,k)),(1,mul(k,k)))
    L=lin((2*a+2,h),(a+4,k))
    Y0=lin((a,D),(-1,mul(h,L)))
    Y1=lin((2,D),(-1,mul(k,L)))
    Y=[Y0,Y1,lin((-1,Y0),(-1,Y1))]
    assert all(v%modulus==0 for v in lin((1,mul(Y0,Y0)),(1,mul(Y0,Y1)),
                                         (1,mul(Y1,Y1)),(3,mul(D,D))))
    middle=[lin((1,D),(1,q)) for q in Y]
    if label=='original':
        last=[lin((1,D),(-1,q)) for q in Y]
    else:
        inverse=pow(square_root_lift(3,sqrt3,p,digits),-1,modulus)
        last=[lin((-1,D),(inverse,Y[(j+1)%3]),(-inverse,Y[(j-1)%3]))
              for j in range(3)]
    if label=='double cover of conic':
        first=[lin((-2,D),(-1,q)) for q in last]
    else:
        first=[lin((1,mul(q,q)),(2,mul(D,D))) for q in Y]
        middle=[mul(D,q) for q in middle]
        last=[mul(D,q) for q in last]
    forms=first+middle+last
    target=sum(rows,[])
    i=next(i for i,c in enumerate(forms[0]) if c%p)
    scale=target[0][i]*pow(forms[0][i],-1,p)%p
    assert scale!=0
    forms=[[scale*c%modulus for c in q] for q in forms]
    assert all((u-v)%p==0 for q,r in zip(forms,target) for u,v in zip(q,r))
    assert all(v%modulus==0 for v in rectangles([mul(q,mul(q,q)) for q in forms]))


def obstruction(p,ids):
    a=[[n//p**j%p for j in range(5)] for n in ids]
    squares=[mul(q,q) for q in a]
    eq=rectangles([mul(q,r) for q,r in zip(a,squares)])
    assert not any(v%p for v in eq)
    J=[]
    for i in range(9):
        for j in range(5):
            f=[[0]*13 for _ in range(9)]
            f[i][j:j+9]=[3*v for v in squares[i]]
            J.append(rectangles(f))
    kernel=rref(J,[0]*52,p)[1]
    rank=45-len(kernel)
    if rank==40:
        for tangent in kernel:
            v=[tangent[i:i+5] for i in range(0,45,5)]
            Q=rectangles([mul(q,mul(w,w)) for q,w in zip(a,v)])
            if rref(J,Q,p) is None:
                break
        else: raise ValueError('quadratic obstruction vanished')
    soluble=rref(J,[-v//p for v in eq],p) is not None
    return rank,soluble


def run(lines):
    counts=Counter()
    for line in lines:
        if not line.startswith('orbit '):continue
        left,right=line.split(':')
        _,prime,_,rank=left.split()
        ids=list(map(int,right.split()))
        jac,sol=obstruction(int(prime),ids)
        p=int(prime)
        label,rows,sqrt3=model(p,[[n//p**j%p for j in range(5)] for n in ids],int(rank))
        lift_model(label,rows,sqrt3,p)
        counts[p,label,jac,sol]+=1
    expected={
        5: {('original',40,True):1},
        11: {('original',40,True):1,('mixed',40,True):1,
             ('double cover of conic',39,True):42},
    }
    if not counts:
        raise ValueError('no residue orbits in input')
    for prime in {key[0] for key in counts}:
        observed={key[1:]:n for key,n in counts.items() if key[0]==prime}
        assert observed==expected[prime], (prime,observed)
    print('orbit counts (prime, geometric model, Jacobian rank, first lift)',sorted(counts.items()))
    print('Algebraic lift of each representative checked modulo p^8.')


if __name__=='__main__':run(sys.stdin)
