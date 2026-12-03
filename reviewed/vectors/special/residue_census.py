"""Binary residue grids in degrees 4--6 and ternary bad frames in degrees 4 and 5."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from bad_corner import binary_corner, ternary_corner

from quartic_reduction import binary_product, binary_gcd, binary_quotient


def reorders(g):
    for table in (g, tuple(zip(*g))):
        for p in permutations(range(3)):
            yield tuple(sorted(tuple(r[i] for i in p) for r in table))


def canon(g):
    return min(reorders(g))


def gcd2(forms, d):
    from functools import reduce
    a = reduce(binary_gcd, forms, 0)
    return (a.bit_length()-1 + d+1-max(f.bit_length() for f in forms)) if a else d


def binary(d, bad):
    size = 1 << (d+1)
    forms = range(size)
    cubes = [binary_product(x,binary_product(x,x)) for x in forms]
    roots = {y:x for x,y in enumerate(cubes)}
    by_gap = defaultdict(list)
    for x,y in combinations(forms,2):
        by_gap[cubes[x]^cubes[y]].extend(((x,y),(y,x)))
    @cache
    def strip(a,b):
        if a==b:
            nonzero=set(a)-{0}
            if not nonzero:return True
            lcm=1
            for x in nonzero:lcm=binary_product(lcm,binary_quotient(x,binary_gcd(x,lcm)))
            return 2*(lcm.bit_length()-1+d+1-min(x.bit_length() for x in nonzero))<=3*d
        seen=set()
        for x,y in zip(a,b):
            pair=tuple(sorted((x,y)))
            if pair in seen and 2*gcd2(pair,d)<d:return False
            seen.add(pair)
        return True

    def all_grids():
        for row in combinations_with_replacement(forms,3):
            yield (row,)*3
        for pairs in by_gap.values():
            for cols in combinations_with_replacement(pairs,3):
                a,b=map(tuple,zip(*cols))
                if len(set(a))==1 or not strip(a,b):continue
                for c0 in forms:
                    shift=cubes[c0]^cubes[a[0]]
                    if all((cubes[x]^shift) in roots for x in a[1:]):
                        yield a,b,tuple(roots[cubes[x]^shift] for x in a)

    def tables():
        out={tuple(forms)}
        for _ in range(3):
            for table in list(out):
                out.add(tuple(int(f'{n:0{d+1}b}'[::-1],2) for n in table))
                out.add(tuple(sum((sum(comb(i,j) for i in range(j,d+1) if n>>i&1)%2)<<j
                                   for j in range(d+1)) for n in table))
        assert len(out)==6
        return out
    changes=tables()
    C=[tuple(sum(1 for i,j,k in product(range(d+1),repeat=3) if i+j+k==h and
                 all(x>>n&1 for n in (i,j,k))) for h in range(3*d+1)) for x in forms]

    def linear_lift(g):
        rows={}
        width=9*(d+1)
        for i,j in product((1,2),repeat=2):
            pos=(0,j,3*i,3*i+j)
            vals=[g[z//3][z%3] for z in pos]
            for h in range(3*d+1):
                f=sum(s*C[x][h] for s,x in zip((1,-1,-1,1),vals))
                assert f%2==0
                word=(f//2%2)<<width
                for z,x in zip(pos,vals):
                    for k in range(d+1):
                        if h>=k and (h-k)%2==0 and x>>((h-k)//2)&1:
                            word ^= 1<<(z*(d+1)+k)
                while word:
                    bit=word&-word
                    if bit==1<<width:return False
                    if bit not in rows:
                        rows[bit]=word
                        break
                    word ^= rows[bit]
        return True

    seen=set()
    counts=Counter()
    after=Counter()
    corners=Counter()
    next_lift=Counter()
    for g in all_grids():
        h=gcd2(sum(g,()),d)
        if not any(sum(g,())) or h and not bad:continue
        if not all(strip(a,b) for table in (g,tuple(zip(*g))) for a,b in combinations(table,2)):continue
        key=canon(g)
        if key in seen:continue
        seen.update(canon(tuple(tuple(ch[x] for x in row) for row in g)) for ch in changes)
        if linear_lift(g):
            tag=h,len(set(sum(g,())))
            counts[tag]+=1
            if collapsed_tangent(g,d,2,lambda x: [(x>>i)&1 for i in range(d+1)]):
                after[tag]+=1
                if d==4 and h and binary_corner(g,d,gcd2):
                    corners[tag]+=1
                    ok=True
                    for table in (g,tuple(zip(*g))):
                        if not table[0]==table[1]==table[2] or not all(table[0]):continue
                        levels=table[0]
                        a=[[(x>>i)&1 for i in range(5)] for x in levels]
                        _,kernel=representation_basis(a,4,2)
                        if len(kernel)==1:
                            from collapsed_product import bad_triangle_lift
                            ok=bad_triangle_lift(a,[kernel[0][j:j+5] for j in (0,5,10)],2)
                            break
                    if ok:
                        next_lift[tag]+=1
                        if h==1:
                            print('bad binary common linear divisor, representative',g)
                if d==6 and not h:
                    from collapsed_product import test, first_lift
                    a,b,c=set(sum(g,()))
                    qs=tuple(tuple((v>>i)&1 for i in range(4)) for v in
                             (binary_gcd(a,b),binary_gcd(a,c),binary_gcd(b,c)))
                    print('sextic triangular levels',sorted((a,b,c)))
                    result=test(2,qs,0)
                    if result and result[4]:
                        assert len(result[4])==1
                        first_lift(2,qs)
    print('binary degree',d,'orbit counts by (common degree, number of levels)',sorted(counts.items()),flush=True)
    if d==4:print('after mixed difference',sorted(corners.items()),'and divided rectangles',sorted(next_lift.items()))
    print('after second divided difference',sorted(after.items()),flush=True)
    strip.cache_clear()
    return counts


def representation_basis(a,d,p):
    from collapsed_product import delta,mul,rref
    cols=[]
    for i,k in product(range(3),range(d+1)):
        z=[[0]*(3*d+1) for _ in range(3)]
        aa=mul(a[i],a[i])
        z[i][k:k+len(aa)]=aa
        cols.append(delta(z))
    _,kernel=rref(cols,[0]*(6*d+2),p)
    return cols,kernel


def collapsed_tangent(g,d,p,decode):
    from collapsed_product import delta,mul,lin,solve
    for table in (g,tuple(zip(*g))):
        if not table[0]==table[1]==table[2]:continue
        levels=table[0]
        if len(set(levels))!=3 or not all(levels):continue
        a=[decode(x) for x in levels]
        # Determine the kernel dimension by the lcm before forming a matrix.
        if p==2:
            lcm=1
            for x in levels:
                lcm=binary_product(lcm,binary_quotient(x,binary_gcd(lcm,x)))
            if 2*(lcm.bit_length()-1+d+1-min(x.bit_length() for x in levels))!=3*d:continue
        cols,kernel=representation_basis(a,d,p)
        if len(kernel)!=1:continue
        v=[kernel[0][i:i+d+1] for i in range(0,3*(d+1),d+1)]
        quad=delta([mul(x,mul(y,y)) for x,y in zip(a,v)])
        cubic=delta([mul(y,mul(y,y)) for y in v])
        return any(solve(cols,lin((1,quad),(s,cubic)),p) is not None
                   for s in (range(3) if p==3 else (0,)))
    return True


def ternary_images(triple):
    def transform(q,M):
        a,b,c,d=M
        out=[0]*5
        for i,k in enumerate(q):
            for j in range(i+1):
                for l in range(5-i):
                    out[j+l]+=k*comb(i,j)*a**j*b**(i-j)*comb(4-i,l)*c**l*d**(4-i-l)
        return tuple(v%3 for v in out)
    forms=[]
    for M in product(range(3),repeat=4):
        if (M[0]*M[3]-M[1]*M[2])%3:
            rows=[transform(q,M) for q in triple]
            for sign in (1,-1):forms.append(tuple(sorted(tuple((sign*x)%3 for x in q) for q in rows)))
    return forms


def ternary_key(triple):return min(ternary_images(triple))


def ternary(d):
    """Factor out the full common H. PGL2 is left unquotiented in these counts."""
    counts=Counter()
    after=Counter()
    divided=Counter()
    deep={}
    lift_cache={}
    key_cache={}
    for m in range(d):
        h=d-m
        size=3**(m+1)
        coeff=[tuple(n//(3**j)%3 for j in range(m+1)) for n in range(size)]
        neg=[sum((-v%3)*3**j for j,v in enumerate(q)) for q in coeff]
        @cache
        def gcd(a,b):
            while b:
                a=list(a)
                while len(a)>=len(b):
                    v=a[-1]*pow(b[-1],-1,3)
                    for i,x in enumerate(reversed(b),1):
                        a[-i]=(a[-i]-v*x)%3
                    while a and not a[-1]:a.pop()
                a,b=b,tuple(a)
            if not a:return ()
            v=pow(a[-1],-1,3)
            return tuple(x*v%3 for x in a)
        def trim(q):
            n=len(q)
            while n and not q[n-1]:n-=1
            return q[:n]
        aff=[trim(q) for q in coeff]
        @cache
        def gp(a,b):
            return len(gcd(aff[a],aff[b]))-1+m+1-max(len(aff[a]),len(aff[b])) if a or b else m
        def gt(a,b,c):
            return len(gcd(gcd(aff[a],aff[b]),aff[c]))-1+m+1-max(len(aff[a]),len(aff[b]),len(aff[c]))
        # Common H can be normalized by its first nonzero coefficient. Up to
        # common sign, each primitive triple then has a unique representation.
        factors=(3**(h+1)-1)//2
        for a,b,c in combinations_with_replacement(range(size),3):
            if not c or gt(a,b,c) or (a,b,c)>tuple(sorted((neg[a],neg[b],neg[c]))):continue
            entries=[u for u in (a,b,c) if u]
            if any(2*(h+gp(i,j))<d for i,j in combinations((a,b,c),2) if i!=j):continue
            if len(entries)==3:
                lcm=3*m-gp(a,b)-gp(b,c)-gp(a,c) # total gcd is zero in degree
            elif len(entries)==2:
                lcm=2*m-gp(*entries)
            else:lcm=m
            if 2*(h+lcm)>3*d:continue
            counts[h,'one axis or constant']+=factors
            remaining=factors
            if d==4 and len(entries)==3 and 2*(h+lcm)==3*d:
                from ternary_sextic import section_divides
                from collapsed_product import mul,lin,red
                # All forms here are homogeneous; affine polynomials are
                # padded back to their stated degree, including infinity.
                def quo(x,y):
                    rem=list(x)
                    q=[0]*(len(x)-len(y)+1)
                    for i in range(len(rem)-1,len(y)-2,-1):
                        v=rem[i]*pow(y[-1],-1,3)%3
                        q[i-len(y)+1]=v
                        for j,t in enumerate(reversed(y)):rem[i-j]=(rem[i-j]-v*t)%3
                    assert not any(rem)
                    return tuple(q)
                axes=(a,b,c)
                lc=(1,)
                for x in axes:
                    lc=tuple(red(mul(lc,quo(aff[x],gcd(lc,aff[x]))),3))
                # lc has primitive homogeneous degree lcm before restoring H.
                vv=[]
                for x in axes:
                    q=list(quo(lc,aff[x]))
                    q += [0]*(lcm-m+1-len(q))
                    vv.append(mul(q,q))
                sqdiv=[]
                for i,j in combinations(range(3),2):
                    q=list(gcd(aff[axes[i]],aff[axes[j]]))
                    q += [0]*(gp(axes[i],axes[j])+1-len(q))
                    sqdiv.append(q)
                remaining=0
                factorsH=[q for q in product(range(3),repeat=h+1) if next((x for x in q if x),0)==1]
                for H in factorsH:
                    quad=[mul(mul(H,coeff[x]),mul(v,v)) for x,v in zip(axes,vv)]
                    cub=[mul(v,mul(v,v)) for v in vv]
                    div=[red(mul(mul(H,q),mul(H,q)),3) for q in sqdiv]
                    for beta in range(3):
                        rema=[red(lin((1,u),(beta,w)),3) for u,w in zip(quad,cub)]
                        if all(section_divides(q,red(lin((1,rema[i]),(-1,rema[j])),3))
                               for (i,j),q in zip(combinations(range(3),2),div)):
                            full=[red(mul(H,coeff[x]),3) for x in axes]
                            ordered=tuple(sorted(tuple(v) for v in full))
                            if ordered not in key_cache:
                                for col in ternary_images(ordered):
                                    key_cache[col]=ordered
                            representative=key_cache[ordered]
                            if representative not in lift_cache:
                                from collapsed_product import bad_triangle_lift
                                lift_cache[representative]=bad_triangle_lift(full,vv,3)
                            if lift_cache[representative]:remaining+=1
                            if h==1 and lift_cache[representative]:
                                divided[h]+=1
                                deep[ternary_key(full)]=True
                            break
            after[h,'one axis or constant']+=remaining
        for a,b in product(range(size),repeat=2):
            if a in (b,neg[b]) or gp(a,b):continue
            if (a,b)!=min((a,b),(neg[a],neg[b]),(a,neg[b]),(neg[a],b)):continue
            if 2*h<d:continue
            # Repeated row/column must also satisfy the lcm bound.
            if 2*(h+(2*m if a and b else m))>3*d:continue
            counts[h,'two axes']+=factors
            if d==4:
                normalized=[q for q in product(range(3),repeat=h+1) if next((x for x in q if x),0)==1]
                after[h,'two axes']+=sum(ternary_corner(H,coeff[a],coeff[b],d) for H in normalized)
            else:
                after[h,'two axes']+=factors
        gcd.cache_clear()
        gp.cache_clear()
    print('ternary bad degree',d,'by (common degree, axes), before source changes',sorted(counts.items()),flush=True)
    if d==4:
        model_profiles=([[0,0,1,0,0],[0,1,1,0,0],[0,0,1,0,2]],
                        [[0,1,2,0,0],[1,0,2,0,0],[0,1,2,2,1]])
        assert set(deep)=={ternary_key(t) for t in model_profiles} and divided[1]==36
        print('ternary common-linear shapes',divided[1],'source orbits',sorted(deep))
    if d==4:print('after second divided difference at 3',sorted(after.items()),flush=True)
    return counts


if __name__=='__main__':
    for d in (4,5,6):
        binary(d,d<=5)
    for d in (4,5):
        ternary(d)
