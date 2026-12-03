from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, log
from pathlib import Path
import sys


def cube_root(n):
    if n < 0:
        r = cube_root(-n)
        return None if r is None else -r
    r = floor_cube_root(n)
    return r if r**3 == n else None


def floor_cube_root(n):
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x*x)) // 3
        if y >= x:
            return x
        x = y


def grids(seed, limit):
    cubes = {n**3: n for n in range(1, 60000)}
    done = 0
    for line in Path(seed).read_text().splitlines():
        p, q = map(int, line.split())
        first = [x**3 for x in range(1, 20001)
                 if x**3+p in cubes and x**3+q in cubes]
        if len(first) != 2:
            continue
        for h in range(1, floor_cube_root(p - 1) + 1):
            if p % h:
                continue
            t = 4*(p//h) - h*h
            if t <= 0 or t % 3:
                continue
            s = isqrt(t//3)
            if s*s != t//3 or (s-h) % 2 or s <= h:
                continue
            x = ((s-h)//2)**3
            if x in first or cube_root(x+q) is not None:
                continue
            yield (0, p, q), (-first[0], -first[1], -x)
            done += 1
            if done == limit:
                return


def multiply(z, w, D):
    a, b = z
    c, d = w
    return a*c + D*b*d, a*d + b*c


def conjugate(z):
    return z[0], -z[1]


def norm(z, D):
    a, b = z
    return a*a - D*b*b


def roots_on_monotone_ranges(f, n, a):
    t = isqrt(n)
    bound = 2*t + floor_cube_root(abs(2*a)) + 4
    for lo, hi, sign in ((-bound, -t-1, 1), (-t, t, -1), (t+1, bound, 1)):
        while lo <= hi:
            r = (lo + hi) // 2
            y = f(r) * sign
            if y == 0:
                yield r
                break
            if y < 0:
                lo = r + 1
            else:
                hi = r - 1


def cube_in_field(z, D):
    a, b = z
    n = cube_root(norm(z, D))
    if n is None:
        return False
    assert n > 0
    if not b:
        return cube_root(a) is not None
    f = lambda r: r**3 - 3*n*r - 2*a
    for r in roots_on_monotone_ranges(f, n, a):
        x = Fraction(r*r - 4*n, D)
        if x < 0:
            continue
        u, v = isqrt(x.numerator), isqrt(x.denominator)
        if u*u != x.numerator or v*v != x.denominator:
            continue
        root = (Fraction(r, 2), Fraction(u, 2*v))
        value = multiply(multiply(root, root, D), root, D)
        assert value == z or value == conjugate(z)
        return True
    return False


def signed_products(values, D):
    for exponents in product((-1, 0, 1), repeat=len(values)):
        if next((e for e in exponents if e), 1) < 0:
            continue
        z = (1, 0)
        for value, e in zip(values, exponents):
            if e:
                z = multiply(z, value if e == 1 else conjugate(value), D)
        yield exponents, z


def rank_test(values, D):
    return sum(cube_in_field(z, D) for _, z in signed_products(values, D))


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def coefficients(P, Q):
    e2 = lambda a: sum(x*y for x,y in combinations(a, 2))
    S = sum(P)-sum(Q)
    B = e2(P)-e2(Q)
    E = P[0]*P[1]*P[2]-Q[0]*Q[1]*Q[2]
    return S, B, E


def residue_checks(P, Q, S, B, E, D):
    # Split h, with p = 2 mod 3 so each radicand in F_p has one cube root.
    # Use F_p(w) to check all three factors and the successor h.
    omega = ((1, 0), (0, 1), (-1, -1))
    for p in (n for n in range(11, 500, 6) if prime(n)):
        if S*D % p == 0:
            continue
        rhos = [r for r in range(p) if (S*r*r-B*r+E) % p == 0]
        if not rhos or any((a-b) % p == 0 for a in P for b in Q):
            continue
        m = lambda z, w: ((z[0]*w[0]-z[1]*w[1]) % p,
                          (z[0]*w[1]+z[1]*w[0]-z[1]*w[1]) % p)
        d = lambda z, w: ((z[0]-w[0]) % p, (z[1]-w[1]) % p)
        for rho in rhos:
            a, b = [(t-rho) % p for t in P], [(t-rho) % p for t in Q]
            e = (2*p-1)//3
            x, y = [pow(t,e,p) for t in a], [pow(t,e,p) for t in b]
            assert [pow(t,3,p) for t in x+y] == a+b
            px, py = x[0]*x[1]*x[2], y[0]*y[1]*y[2]
            for w in omega:
                yy = [m(w, (t, 0)) for t in y]
                assert d((px % p, 0), m(m(yy[0],yy[1]), yy[2])) == (0, 0)
            for i, j in product(range(3), repeat=2):
                fs = [d((x[i], 0), m(w, (y[j], 0))) for w in omega]
                assert m(m(fs[0], fs[1]), fs[2]) == ((P[i]-Q[j]) % p, 0)
                orbit = [d(m(v, (x[i], 0)), m(w, (y[j], 0)))
                         for v, w in product(omega, repeat=2)]
                assert tuple(sum(z[k] for z in orbit)%p for k in range(2)) == (0, 0)
                N = (1, 0)
                for z in orbit:
                    N = m(N, z)
                assert N == (pow(P[i]-Q[j], 3, p), 0)
        return len(rhos)
    return 0


def ordp(n, p):
    e = 0
    assert n
    while n % p == 0:
        n //= p
        e += 1
    return e


def tame_example(P, Q, S, B, E):
    for p in (n for n in range(7, 150, 6) if prime(n)):
        for r in range(p):
            if (S*r*r-B*r+E) % p or (2*S*r-B) % p == 0:
                continue
            roots = {z**3 % p: z for z in range(p)}
            for i, j in product(range(3), repeat=2):
                c = cube_root(P[i]-Q[j])
                a, b = (P[i]-r) % p, (Q[j]-r) % p
                if c is None or c % p or not a or a not in roots or b not in roots:
                    continue
                e = 3*ordp(c,p)
                modulus = p**(e+1)
                def lift(z, f):
                    for k in range(1, e+1):
                        z = next(z+l*p**k for l in range(p) if f(z+l*p**k) % p**(k+1) == 0)
                    return z
                rr = lift(r, lambda z: S*z*z-B*z+E)
                x = lift(roots[a], lambda z: z**3-P[i]+rr)
                y = lift(roots[b], lambda z: z**3-Q[j]+rr)
                w = lift(next(z for z in range(p) if (z*z+z+1)%p == 0),
                         lambda z: z*z+z+1)
                v = [ordp((x-w**k*y) % modulus,p) for k in range(3)]
                assert sorted(v) == [0,0,e]
                return p, i, j, c, v


def wild_example(P, Q, S, B, E):
    for r in range(27):
        if (S*r*r-B*r+E)%27 or (2*S*r-B)%3 == 0:
            continue
        for i,j in product(range(3), repeat=2):
            c = cube_root(P[i]-Q[j])
            if c is None or c%3 or (P[i]-r)%9 not in (1,8):
                continue
            e = ordp(c,3)
            modulus = 3**(3*e+1)
            rr = next(z for z in range(r,modulus,27) if (S*z*z-B*z+E)%modulus == 0)
            x = next(z for z in range(modulus) if (z**3-P[i]+rr)%modulus == 0)
            y = next(z for z in range(modulus) if (z**3-Q[j]+rr)%modulus == 0)
            v = [2*ordp((x-y)%modulus,3),1,1]
            assert v[0] == 6*e-2
            # x-y*w=(x-y)+y*(1-w), and x-y*w^2=(x-y)+y*(1-w^2).
            assert y%3 and (x-y)%3 == 0
            return i,j,c,v


def first_grid_projective_height(U, C, D):
    q = 3**7
    d = -3*79*3027361*67998115088147
    assert D == q*q*d and d%4 == 1
    # Integral basis 1, theta with theta=(1+sqrt(d))/2.
    # The norm of the ideal of the six marks is the index of its lattice.
    vectors = []
    for m, b in U:
        a = m-b*q
        b = 2*b*q
        vectors.extend([(a,b), (b*((d-1)//4), a+b)])
    ideal_norm = gcd(*(a*d1-b*c for (a,b),(c,d1) in combinations(vectors,2)))
    content = gcd(*C)
    max_norm = max(norm(u,D) for u in U)
    assert max_norm*content**3 <= 144*ideal_norm*max(C)**3
    h_mark = log(Fraction(max_norm,ideal_norm))/2
    h_cell = log(max(C)//content)
    print("First grid projective heights (cells, marked), common ideal norm:",
          h_cell, h_mark, ideal_norm)


def main(seed, limit):
    stats = Counter()
    tame, wild = None, None
    for P,Q in grids(seed, limit):
        S,B,E = coefficients(P,Q)
        D = B*B-4*S*E
        assert D < 0 or isqrt(D)**2 != D
        h = lambda t: S*t*t-B*t+E
        J = P[2]-Q[2]
        C = [p-q for p in P for q in Q]
        stats["grids"] += 1
        stats["distinct cells"] += len(set(C)) == 9
        stats["discriminant positive"] += D > 0
        stats["discriminant negative"] += D < 0
        assert D >= 0 or D % 3 or isqrt(-D//3)**2 != -D//3
        T = P+Q
        U = [(2*S*t-B, -1) for t in T]
        for i in range(6):
            assert norm(U[i],D) == 4*S*h(T[i])
        assert multiply(multiply(U[0],U[1],D),U[2],D) == multiply(multiply(U[3],U[4],D),U[5],D)
        assert all(U[i][0]-U[3+j][0] == 2*S*(P[i]-Q[j]) for i,j in product(range(3), repeat=2))
        complete = (0,1,3,4)
        standard = [(4*S*m, -4*S) for m,_ in U]
        assert all(cube_root(h(T[i])) is not None for i in complete)
        assert all(cube_root(h(T[i])) is None and cube_root(h(T[i])//J) is not None for i in (2,5))
        for i,j in combinations(complete,2):
            stats["equal complete pairs"] += cube_in_field(multiply(standard[i], conjugate(standard[j]),D),D)
            stats["complete pairs"] += 1
        stats["four standard classes independent"] += rank_test([standard[i] for i in complete],D) == 1
        differences = [multiply(standard[i],conjugate(standard[0]),D) for i in (1,3,4)]
        assert rank_test(differences,D) == 1
        fifth = tuple(J*z for z in multiply(standard[2],conjugate(standard[0]),D))
        assert cube_root(norm(fifth,D)) is not None
        stats["affine rank 4 after artificial completion"] += rank_test(differences+[fifth],D) == 1
        # A noncube J is independent of every cube-norm class in F.
        assert cube_root(J) is None and cube_root(J*J) is None
        stats["affine rank 4 before artificial completion"] += 1
        stats["tested residue roots"] += residue_checks(P,Q,S,B,E,D)
        if tame is None:
            t = tame_example(P,Q,S,B,E)
            if t:
                tame = P,Q,t
        if wild is None:
            w = wild_example(P,Q,S,B,E)
            if w:
                wild = P,Q,w
        if stats["grids"] == 1:
            r = multiply(U[0],conjugate(U[1]),D)
            den = norm(U[1],D)
            A, B1, C1 = den*den, -2*r[0]*den, norm(r,D)
            g = gcd(A,gcd(B1,C1))
            A, B1, C1 = A//g, B1//g, C1//g
            a, b = complex(r[0],0), D**0.5*r[1]
            h_r = (log(A)+sum(log(max(1,abs((a+s*b)/den))) for s in (-1,1)))/2
            print("First grid P, Q, D:", P,Q,D)
            print("First row ratio primitive polynomial:", A,B1,C1, "h(r):",h_r)
            print("First row ratio norm:", Fraction(C1,A))
            print("Norm valuation at 23:", ordp(C1,23)-ordp(A,23))
            print("Ratio degrees and heights, depths 1 through 3:",
                  [(2*3**n, h_r/3**n) for n in range(1,4)])
            if D == -233349566335403570674885634751:
                first_grid_projective_height(U,C,D)
    print(dict(stats))
    print("Tame example (P,Q,(p,i,j,cell root,valuations)):",tame)
    print("Wild example (P,Q,(i,j,cell root,valuations)):",wild)


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]))
