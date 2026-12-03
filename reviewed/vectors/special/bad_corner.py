"""Leading mixed difference at the intersection of a repeated row and column."""
from itertools import product
from functools import cache
from quartic_reduction import binary_gcd,binary_product,binary_quotient


def binary_corner(table,d,gcd_degree):
    def repeated_axis(rows):
        if len(set(rows))!=2:return None
        return next((row,other) for row in rows if rows.count(row)==2 for other in rows if row!=other)
    rows=repeated_axis(tuple(table))
    cols=repeated_axis(tuple(zip(*table)))
    if not rows or not cols:return True
    i,j=table.index(rows[0]),tuple(zip(*table)).index(cols[0])
    k,l=table.index(rows[1]),tuple(zip(*table)).index(cols[1])
    a,b,c=table[i][j],table[i][l],table[k][j]
    if not all((a,b,c)):return True
    def directions(q):
        degree=2*gcd_degree((a,q),d)-d
        if degree<0:return []
        v=binary_quotient(q,binary_gcd(a,q))
        square=binary_product(v,v)
        return [binary_product(w,square) for w in range(1,1<<(degree+1))]
    a2=binary_product(a,a)
    for u,w in product(directions(b),directions(c)):
        uw=binary_product(u,w)
        for e,f in product((0,1),repeat=2):
            rhs=binary_product(uw,a^(e*u)^(f*w))
            # Degree 3d on the right, with a^2 of homogeneous degree 2d.
            if not rhs or (rhs.bit_length()-a2.bit_length()<=d and binary_gcd(rhs,a2)==a2):
                return True
    return False


@cache
def ternary_corner(H,a,b,d):
    from collapsed_product import mul,red
    from ternary_sextic import section_divides
    if not any(a) or not any(b):return True
    h=len(H)-1
    n=2*h-d
    # In a signed checker a,b are the coprime residual levels. The two
    # primitive displacements at H*a are b^2 times forms of degree n.
    right=red(mul(b,b),3)
    right=red(mul(right,right),3)
    left=red(mul(H,a),3)
    monics=[q for q in product(range(3),repeat=n+1) if next((x for x in q if x),0)==1]
    return any(section_divides(left,red(mul(mul(u,v),right),3))
               for i,u in enumerate(monics) for v in monics[i:])
