"""Finite bridge from the common-linear-divisor orbits to their coincident centres."""
from collapsed_product import bad_triangle_lift, mul, red
from quartic_reduction import coordinate_changes
from residue_census import ternary_key


def centres():
    f,g,h,i=[1,1,1],[0,1],[1,0],[1,1]
    b=[mul(u,u) for u in (mul(h,i),mul(g,i),f)]
    for H,c in ((h,[[0,2,4,3,1],[0,1,3,4,2],[0,-1,-2,-2,-1]]),
                (i,[[0,2,2,1,0],[0,1,2,2,0],[0,-1,-1,-1,0]])):
        a=[mul(H,q) for q in (mul(f,g),mul(f,h),mul(i,mul(g,h)))]
        yield a,b,sum(a+b+c,[])+[0,0]


def run():
    changes=coordinate_changes()
    def key2(row):
        return min(tuple(sorted(t[x] for x in row)) for t in changes)
    binary,ternary=set(),set()
    for a,b,centre in centres():
        for p in (2,3):
            forms=[red(q,p) for q in a]
            if p==2:
                binary.add(key2([sum(x<<i for i,x in enumerate(q)) for q in forms]))
            else:ternary.add(ternary_key(forms))
            print('checking exact bad centre, prime',p,'A',forms,flush=True)
            assert not bad_triangle_lift(forms,b,p,depth=14,centre=centre)
    assert binary=={key2(v) for v in ((6,7,9),(6,9,14))}
    assert ternary=={ternary_key(row) for row in
                    ([[0,0,1,0,0],[0,1,1,0,0],[0,0,1,0,2]],
                     [[0,1,2,0,0],[1,0,2,0,0],[0,1,2,2,1]])}
    print('All four residue orbits are exhausted.')


if __name__=='__main__':run()
