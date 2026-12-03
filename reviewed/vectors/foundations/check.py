from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
import subprocess
import sys


def icbrt(n):
    if n < 0:
        return -icbrt(-n)
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x*x)) // 3
        if y >= x:
            return x
        x = y


def zcube(n):
    x = icbrt(n)
    return x if x**3 == n else None


def grids(path, limit):
    bound = 20000
    small = [n**3 for n in range(1, bound + 1)]
    cubes = {n**3: n for n in range(1, 3 * bound)}
    seen = set()
    for line in Path(path).read_text().splitlines():
        p, q = map(int, line.split())
        tri = [cubes[a] for a in small if a+p in cubes and a+q in cubes]
        if len(tri) != 2:
            continue
        for h in range(1, icbrt(p-1) + 1):
            if p % h:
                continue
            t = 4*(p//h) - h*h
            if t <= 0 or t % 3:
                continue
            s = isqrt(t//3)
            if 3*s*s != t or (s-h) % 2 or s <= h:
                continue
            x = (s-h)//2
            if x in tri or zcube(x**3+q) is not None:
                continue
            P, R = (0, p, q), tuple(-r**3 for r in (*tri, x))
            cells = [a-b for a in P for b in R]
            if min(cells) <= 0 or len(set(cells)) != 9:
                continue
            key = tuple(sorted(cells))
            if key in seen:
                continue
            seen.add(key)
            yield P, R
            if len(seen) == limit:
                return


def e2(t):
    return sum(a*b for a, b in combinations(t, 2))


def fac(n):
    return Counter(map(int, subprocess.check_output(['factor', str(abs(n))]).split()[1:]))


def ordp(n, p):
    if not n:
        return float('inf')
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def add(A, B):
    x, y = A
    u, v = B
    if x == u and y == -v:
        return None, None
    slope = Q(3*x*x, 2*y) if A == B else Q(y-v, x-u)
    x3 = slope*slope-x-u
    return (x3, slope*(x-x3)-y), slope


def search_zero(f, lo, hi, direction):
    while lo <= hi:
        m = (lo + hi)//2
        y = direction*f(m)
        if not y:
            yield m
            return
        if y < 0:
            lo = m + 1
        else:
            hi = m - 1


def cube_in_field(z, N, D):
    # z in O_F, Norm(z)=N^3. Any cube root lies in O_F and has integral trace.
    a,b = z
    assert a*a-D*b*b == N**3
    if D > 0 and isqrt(D)**2 == D:
        d = isqrt(D)
        return zcube(a+b*d) is not None and zcube(a-b*d) is not None
    if not b:
        return zcube(a) is not None
    assert N > 0
    f = lambda r: r**3-3*N*r-2*a
    turn = isqrt(N)
    bound = 2*turn + icbrt(abs(2*a)) + 4
    for lo, hi, direction in [(-bound, -turn-1, 1), (-turn, turn, -1), (turn+1, bound, 1)]:
        for r in search_zero(f, lo, hi, direction):
            square = Q(r*r-4*N, D)
            if square >= 0 and isqrt(square.numerator)**2 == square.numerator and isqrt(square.denominator)**2 == square.denominator:
                return True
    return False


def mul(z, w, D):
    a,b = z
    c,d = w
    return a*c+D*b*d, a*d+b*c


def classify(P, R, S, B):
    return [(t, zcube(h), 2*S*t-B, i)
            for i,t in enumerate((*P, *R))
            if (h := product_line(P, R, i)) and zcube(h) is not None]


def product_line(P, R, i):
    if i < 3:
        a,b,c = (P[i]-r for r in R)
    else:
        a,b,c = (p-R[i-3] for p in P)
    return a*b*c


def local(K, points, p):
    # Component labels in Tate's algorithm at p >= 5, after minimization.
    k = ordp(K,p)
    k0 = k % 6
    scale = p**(k//6)
    labels = set()
    for x,y in points:
        if x % scale**2 or y % scale**3:
            label = 'O'
        else:
            x,y = x//scale**2,y//scale**3
            if not k0:
                label = (x%p,y%p)
            elif x % p or y % p or k0 in (1,5):
                label = 'O'
            elif k0 == 3:
                assert (x//p)**3 % p == (-(K//p**k))%p
                label = (x//p)%p
            else:
                yp = y//p**(k0//2)
                assert yp**2 % p == (K//p**k)%p
                label = yp%p
        labels.add(label)
    return k, labels


def run(path, limit):
    stats = Counter()
    types = Counter()
    ranks = Counter()
    examples = {}
    ratios = [Q(0), Q(0)]
    for P,R in grids(path, limit):
        a,b,c = P
        u,w,z = R
        S = sum(P)-sum(R)
        B = e2(P)-e2(R)
        C = a*b*c-u*w*z
        D = B*B-4*S*C
        K = 16*S*S*D
        assert D
        stats['grids'] += 1
        stats['D positive' if D>0 else 'D negative'] += 1
        if D>0 and isqrt(D)**2 == D:
            stats['D square'] += 1
        lines = classify(P,R,S,B)
        assert len(lines)==4
        stats['4 points'] += 1
        points = [(4*S*v,4*S*m) for _,v,m,_ in lines]
        assert all(y*y == x**3+K for x,y in points)
        for p,e in fac(S).items():
            stats['p|S, p='+str(p) if p in (2,3) else 'p|S, p>=5'] += 1
            if p in (2,3):
                stats['raw all singular p='+str(p)] += all(x%p==y%p==0 for x,y in points)
                continue
            k, labels = local(K, points,p)
            types[(e,k,'one nonzero' if len(labels)==1 and 'O' not in labels and k%6 else 'other')] += 1
            if e==1 and k==2:
                assert len(labels)==1 and 'O' not in labels
            if e==1 and (k!=2 or len(labels)!=1):
                examples.setdefault('p||S exceptional', (P,R,p,k,labels))
        for (s,(ts,vs,ms,i)),(t,(tt,vt,mt,j)) in combinations(enumerate(lines),2):
            ratios[0] = max(ratios[0],Q(abs(ts-tt),vs*vt))
            ratios[1] = max(ratios[1],Q(abs(ms+mt),2*S*vs*vt))
            if i<3 and j>=3:
                g = zcube(ts-tt)
                assert g is not None and g>0
                V,W=vs//g,vt//g
                H=V*V+V*W+W*W
                stats['cross pairs'] += 1
                plus, slp = add(points[s],points[t])
                minus, slm = add(points[s],(points[t][0],-points[t][1]))
                if V!=W:
                    assert slp == Q(2*S*g*g,V-W)
                    assert slm == Q(2*H,g)
                    dplus = abs(V-W)//gcd(V-W,2*S*g*g)
                else:
                    assert plus is None
                    assert slm == Q(2*H,g)
                    stats['equal products'] += 1
                    dplus = 0
                dminus = g//gcd(g,2*H)
                assert minus[0].denominator == dminus**2
                assert plus is None or plus[0].denominator == dplus**2
                stats['dminus equals cell root'] += dminus==g
                loss=g//dminus
                while (r:=gcd(loss,2*D))>1:
                    loss//=r
                assert loss==1
                if dminus!=g:
                    examples.setdefault('denominator loss',(P,R,i,j,g,dminus,dplus))
                for p,e in fac(g).items():
                    if 2*D%p:
                        assert ordp(dminus,p)==e
                    else:
                        stats['bad denominator primes'] += 1
                        stats['bad denominator cancellations'] += ordp(dminus,p)<e
        # The class is represented by (4S)*(m - sqrt(D)).
        labels=[(4*S*m,-4*S) for _,v,m,_ in lines]
        roots=[4*S*v for _,v,_,_ in lines]
        trivial=[]
        for i in range(4):
            is_triv=cube_in_field(labels[i],roots[i],D)
            trivial.append(is_triv)
            if is_triv:
                examples.setdefault('trivial class',(P,R,i,D))
            stats['trivial classes'] += is_triv
        kernel=0
        for exps in product((-1,0,1), repeat=4):
            if next((e for e in exps if e),1) < 0:
                continue
            z=(1,0)
            normroot=1
            for (a,b),v,e in zip(labels,roots,exps):
                if e:
                    z=mul(z,(a,e*b),D)
                    normroot*=v
            iscube=cube_in_field(z,normroot,D)
            weight=sum(bool(e) for e in exps)
            kernel += (1 if weight==0 else 2)*iscube
            if weight==2:
                stats['same class' if sum(exps)==0 else 'opposite classes'] += iscube
                if iscube:
                    examples.setdefault('same/opposite class',(P,R,exps,D))
        rank={1:4,3:3,9:2,27:1,81:0}[kernel]
        ranks[(D>0,rank)] += 1
        # Track each grid's rank and D without ancillary files.
        if '--rows' in sys.argv:
            print('row',P,R,D,rank)
    print('counts',dict(stats))
    print('local tame counts (v_p(S),v_p(K),label status)',sorted(types.items()))
    print('line class span ranks (D positive,rank)',sorted(ranks.items()))
    print('max ratios',[(str(r),float(r)) for r in ratios])
    print('examples',examples)


if __name__ == '__main__':
    run(sys.argv[1],int(sys.argv[2]))
