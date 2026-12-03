"""Limits of the three product identities at a collapsed row triple."""
from itertools import product


def mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out


def lin(*terms):
    return [sum(c*v[j] for c,v in terms) for j in range(len(terms[0][1]))]


def red(v,p):
    return [x%p for x in v]


def solve(columns, rhs, p):
    """Row reduction with the free coordinates set to zero."""
    answer = rref(columns,rhs,p)
    return None if answer is None else answer[0]


def delta(triple):
    a,b,c = triple
    return lin((1,a),(-1,b))+lin((1,a),(-1,c))


def test(p,quadratics,beta,verbose=True):
    f,g,h = quadratics
    a = [mul(f,g),mul(f,h),mul(g,h)]
    b = [mul(q,q) for q in (h,g,f)]
    n=len(a[0])
    gauge = next(n*i+j for i in range(3) for j in range(n) if b[i][j]%p)
    scale = pow(b[gauge//n][gauge%n],-1,p)
    b = [red([scale*x for x in q],p) for q in b]
    k0 = pow(scale,-2,p)
    av = [lin((1,a[i]),(beta,b[i])) for i in range(3)]
    cols = []
    for i,j in product(range(3),range(n)):
        u = [[0]*n for _ in range(3)]
        u[i][j] = 1
        cols.append(delta([mul(mul(x,x),y) for x,y in zip(a,u)])+[int(n*i+j==gauge)])
    rhs = [-x for x in delta([mul(v,mul(q,q)) for v,q in zip(av,b)])]+[0]
    solution = solve(cols,rhs,p)
    if solution is None:
        if verbose: print('p',p,'beta',beta,'no second divided difference')
        return
    c = [solution[i:i+n] for i in range(0,3*n,n)]
    live = []
    for k1,k2 in product(range(p),repeat=2):
        for j in range(3):
            k,l = (j+1)%3,(j+2)%3
            v = mul(b[k],b[l])
            w = lin((1,mul(b[k],c[l])),(1,mul(b[l],c[k])))
            a1 = lin((1,mul(av[j],b[j])),(k1,v),(-k0,w))
            a2 = lin((1,mul(av[j],c[j])),(k2,v),(-k1,w),(k0,mul(c[k],c[l])))
            if any(red(a1+a2,p)): break
        else: live.append((k1,k2))
    if verbose: print('p',p,'factors',quadratics,'beta',beta,'product lifts',live)
    return (a,b,c,k0,live,gauge)


profiles = [(2,([0,0,1],[1,0,0],[1,0,1])),
            (2,([1,0,0],[0,1,1],[1,1,1])),
            (3,([0,0,1],[1,0,0],[1,2,1]))]


def initial(p,qs):
    a,b,c,k0,pairs,gauge = test(p,qs,0,False)
    assert len(pairs)==1
    k1,k2 = pairs[0]
    return [x%p for q in a+b+c for x in q]+[0,0,k0,k1,k2],gauge


def equations(z,p,gauge,products=True):
    n=(len(z)-5)//9
    a,b,c = [[z[i:i+n] for i in range(k,k+3*n,n)] for k in range(0,9*n,3*n)]
    d,e,K0,K1,K2 = z[-5:]
    d *= p
    e *= p*p
    unit = 1 if p==3 else 3
    # T^n modulo T(T^2-dT+e), with zero constant coefficient for n>=1.
    R = [(0,0),(1,0),(0,1)]
    for exponent in range(3,7):
        x,y = R[-1]
        R.append((-e*y,x+d*y))
    out = [z[3*n+gauge]-1,z[6*n+gauge]]
    coeff1,coeff2 = [],[]
    for j in range(3):
        A,B,C = a[j],b[j],c[j]
        B2,C2,BC = mul(B,B),mul(C,C),mul(B,C)
        q = [[],mul(mul(A,A),B),lin((1,mul(mul(A,A),C)),(1,mul(A,B2))),
             lin((6,mul(A,BC)),(1,mul(B2,B))),
             lin((3,mul(A,C2)),(3,mul(B2,C))),mul(B,C2),mul(C,C2)]
        for i,dest in enumerate((coeff1,coeff2)):
            # coefficient 3 at T^1,T^2,T^5, otherwise divide the remainder by 3
            dest.append(lin(*[((unit*R[n][i])//(1 if n in (1,2,5) else 3),q[n])
                              for n in range(1,7)]))
        if not products:continue
        S=lin((unit,A),(unit*d//3,B),(unit*(d*d-2*e)//3,C))
        N=lin((unit,mul(A,A)),(unit*d,mul(A,B)),(unit*(d*d-2*e),mul(A,C)),
              (unit*e,B2),(unit*d*e,BC),(unit*e*e,C2),
              (unit*(d*d-4*e)//3,mul(lin((1,B),(d,C)),lin((1,B),(d,C)))))
        k,l=(j+1)%3,(j+2)%3
        xk=lin((1,b[k]),(d,c[k])); xl=lin((1,b[l]),(d,c[l]))
        H=[mul(xk,xl),lin((-1,mul(xk,c[l])),(-1,mul(xl,c[k]))),mul(c[k],c[l])]
        product_coeff = [[0]*(2*len(A)-1) for _ in range(5)]
        for i,scalar in enumerate((K0,K1,K2)):
            for h in range(3):
                product_coeff[i+h]=lin((1,product_coeff[i+h]),(unit*scalar,H[h]))
        out+=lin((1,N),(-1,product_coeff[0]))
        for i,Y in enumerate((B,C)):
            out+=lin((-1,mul(S,Y)),*[(-R[n][i],product_coeff[n]) for n in range(1,5)])
    return out+delta(coeff1)+delta(coeff2)


def rref(columns,rhs,p):
    m=[[v[i]%p for v in columns]+[y%p] for i,y in enumerate(rhs)]
    piv=[]
    for j in range(len(columns)):
        r=len(piv)
        k=next((k for k in range(r,len(m)) if m[k][j]),None)
        if k is None:continue
        m[k],m[r]=m[r],m[k]
        m[r]=red([x*pow(m[r][j],-1,p) for x in m[r]],p)
        for k in range(len(m)):
            if k!=r and m[k][j]:
                m[k]=red(lin((1,m[k]),(-m[k][j],m[r])),p)
        piv.append(j)
    if any(v[-1] for v in m[len(piv):]):return None
    free=[j for j in range(len(columns)) if j not in piv]
    def value(t):
        ans=[0]*len(columns)
        for j,x in zip(free,t): ans[j]=x
        for i,j in enumerate(piv):
            ans[j]=(m[i][-1]-sum(m[i][h]*ans[h] for h in free))%p
        return ans
    origin=value([0]*len(free))
    basis=[red(lin((1,value([int(k==j) for k in free])),(-1,origin)),p) for j in free]
    return origin,basis


def jacobian(z,p,gauge):
    E=equations(z,p,gauge)
    cols=[]
    for j in range(len(z)):
        t=z[:];t[j]+=p
        cols.append([((x-y)//p)%p for x,y in zip(equations(t,p,gauge),E)])
    return cols


def first_lift(p,qs):
    z,gauge=initial(p,qs)
    for b0,c0 in product(range(p),repeat=2):
        if p==3 and b0:continue
        if not any((a+b-b0)%p==0 and (a*b-c0)%p==0 for a,b in product(range(p),repeat=2)):continue
        z[-5:-3]=[b0,c0]
        E=equations(z,p,gauge)
        assert not any(red(E,p))
        cols=jacobian(z,p,gauge)
        lift=rref(cols,[-x//p for x in E],p)
        print('coefficient lift',p,b0,c0,'free digits',None if lift is None else len(lift[1]))


def digit_lifter(z,p,E,cols):
    """Eliminate once, then apply those row operations to each next digit."""
    rows=[list(r) for r in zip(*cols)]
    operations=[]
    pivots=[]
    for j in range(len(cols)):
        r=len(pivots)
        k=next((k for k in range(r,len(rows)) if rows[k][j]),None)
        if k is None:continue
        rows[k],rows[r]=rows[r],rows[k]
        factor=pow(rows[r][j],-1,p)
        rows[r]=red([factor*x for x in rows[r]],p)
        shifts=[(i,row[j]) for i,row in enumerate(rows) if i!=r and row[j]]
        for i,v in shifts:
            rows[i]=red(lin((1,rows[i]),(-v,rows[r])),p)
        operations.append((k,factor,shifts))
        pivots.append(j)
    _,basis=rref(cols,[0]*len(rows),p)
    digits=[tuple(sum(a*v[j] for a,v in zip(coeff,basis))%p for j in range(len(cols)))
            for coeff in product(range(p),repeat=len(basis))]
    def children(t,m):
        val=E(t)
        assert not any(red(val,m))
        rhs=[(-x//m)%p for x in val]
        for r,(k,factor,shifts) in enumerate(operations):
            rhs[k],rhs[r]=rhs[r],rhs[k]
            rhs[r]=rhs[r]*factor%p
            for i,v in shifts:rhs[i]=(rhs[i]-v*rhs[r])%p
        if any(rhs[len(pivots):]):return []
        origin=[0]*len(cols)
        for i,j in enumerate(pivots):origin[j]=rhs[i]
        return [[x+m*((y+w)%p) for x,y,w in zip(t,origin,digit)] for digit in digits]
    return children


def three_tree(depth=4):
    p,qs=profiles[-1]
    z,gauge=initial(p,qs)
    # First four independent coefficient functionals on infinitesimal
    # translation, reverse translation, dilation and common scale of row A.
    action=[]
    for i in range(15):
        j=i%5
        row=[(j+1)*z[i+1] if j<4 else 0,(5-j)*z[i-1] if j else 0,j*z[i],z[i]]
        action.append(row)
    gauges=[]
    from itertools import combinations
    for inds in combinations(range(15),4):
        if rref([action[i] for i in inds],[0]*4,3)[1]==[]:
            gauges=list(inds)
            break
    assert len(gauges)==4
    # Exact embedding printed by ternary_centre.gp, reduced modulo 81.
    centre=[
        12, 21, 34, 21, 12, 12, 27, 43, 32, 16,
        16, 32, 43, 27, 12, 1, 43, 39, 43, 1,
        1, 42, 78, 72, 36, 36, 72, 78, 42, 1,
        0, 32, 40, 32, 0, 0, 49, 25, 33, 57,
        57, 33, 25, 49, 0, 0, 0, 13, 72, 60,
    ]
    def E(t):
        return equations(t,3,gauge)+[t[j]-centre[j] for j in gauges]
    cols=jacobian(z,3,gauge)
    for i,col in enumerate(cols):
        col.extend(int(j==i) for j in gauges)
    children=digit_lifter(z,3,E,cols)
    def solutions(t,m):
        squares={a*a%(3*m) for a in range(3*m)}
        return [v for v in children(t,m) if (v[45]**2-4*v[46])%(3*m) in squares]
    live=[z]
    print('ternary gauges',gauges)
    for k in range(1,depth):
        live=[v for t in live for v in solutions(t,3**k)]
        print('split-node residue pairs, normalized vectors modulo',3**(k+1),len(live),flush=True)
        if not live:break
    assert live and all(red(t,9)==red(centre,9) for t in live)
    print('Every surviving vector matches the exact centre modulo 9.')
    return live


def bad_triangle_lift(a,b,p,depth=2,centre=None):
    """Two divided rectangle equations when the tangent is a line but its entries meet."""
    n=len(a[0])
    gauge=next(i for i,v in enumerate(sum(b,[])) if v%p)
    scale=pow(sum(b,[])[gauge],-1,p)
    b=[red([scale*v for v in q],p) for q in b]
    cols=[]
    for i,k in product(range(3),range(n)):
        z=[[0]*(3*n-2) for _ in range(3)]
        aa=mul(a[i],a[i])
        z[i][k:k+len(aa)]=aa
        cols.append(delta(z)+[int(n*i+k==gauge)])
    nodepairs={( (x+y)%p,x*y%p) for x,y in product(range(p),repeat=2)}
    for d0,e0 in sorted(nodepairs):
        beta=d0 if p==3 else 0
        av=[lin((1,x),(beta,y)) for x,y in zip(a,b)]
        rhs=[-x for x in delta([mul(v,mul(q,q)) for v,q in zip(av,b)])]+[0]
        c=solve(cols,rhs,p)
        if c is None:continue
        z=red(sum(a+b,[])+c,p)+[d0,e0,0,0,0]
        E=equations(z,p,gauge,False)
        assert not any(red(E,p))
        jac=[]
        for i in range(len(z)-3):
            u=z[:];u[i]+=p
            jac.append([((x-y)//p)%p for x,y in zip(equations(u,p,gauge,False),E)])
        if solve(jac,[-x//p for x in E],p) is None:continue
        if depth==2:return True
        assert centre is not None
        action=[]
        fixed=[]
        for i in range(3*n):
            j=i%n
            v=[(j+1)*z[i+1] if j<n-1 else 0,(n-j)*z[i-1] if j else 0,j*z[i],z[i]]
            if not rref(action+[v],[0]*4,p)[1]:
                action.append(v);fixed.append(i)
        target=centre
        def fun(t):
            return equations(t+[0,0,0],p,gauge,False)+[t[j]-target[j] for j in fixed]
        for j,col in enumerate(jac):col.extend(int(i==j) for i in fixed)
        t=z[:-3]
        children=digit_lifter(t,p,fun,jac)
        live=[t]
        counts=[]
        for k in range(1,depth):
            m=p**k
            modulus=p*m*(4 if p==2 else 1)
            squares={u*u%modulus for u in range(modulus)}
            live=[v for q in live for v in children(q,m) if
                  (v[-2]**2-4*v[-1])%modulus in squares]
            close=8 if p==2 else 9
            node=32 if p==2 else 9
            if p*m>=node:
                live=[v for v in live if any((x-y)%close for x,y in zip(v,centre)) or v[-2]%node]
            counts.append(len(live))
            if not live:break
        print('bad divided depth',p,d0,e0,counts,flush=True)
        if live:return True
    return False


if __name__ == '__main__':
    for p,qs in profiles:
        for beta in (range(3) if p==3 else (0,)):
            test(p,qs,beta)
        first_lift(p,qs)
    three_tree(4)


