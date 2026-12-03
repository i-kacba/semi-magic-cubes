"""Exact examples and local checks for the two conic families."""
from fractions import Fraction as Q
from itertools import permutations, product

from verify import e_values, lam, root, triple


def torus(z):
    a, b = z*z+16*z-5, z*z-16*z-5
    c, d = z*z+14*z+5, z*z-14*z+5
    return (2*a, b, 2*c), (a, 2*b, 2*d)


def reflection(t):
    x = Q(1, 2) - (48-12*t)/(48-36*t*t)
    y = Q(1, 6) + t*(x-Q(1, 2))
    return (1+x, 1-x, Q(3, 2)+y), (1+x, 1-x, Q(3, 2)-y)


def field_cubes(p):
    return {i**3 % p for i in range(p)}


def can_reduce_compatibly(p, a, b):
    C = field_cubes(p)
    A = tuple(x**3 % p for x in a)
    B = tuple(x**3 % p for x in b)
    for K in permutations(B):
        ts = [x+y for x, y in zip(A, K)]
        Es = [(sum(ts)-2*x)*pow(2, -1, p) % p for x in ts]
        if all(e in C for e in Es):
            return True
    return False


def genus10_reduction(p, A, B):
    C = field_cubes(p)
    possible_alignments = 0
    for a, b, c in set(permutations(A)):
        if a % p == 0:
            continue
        for d, e, f in set(permutations(B)):
            if (a*b-d*e) % p or (a+b-c-d-e+f) % p:
                continue
            possible_alignments += 1
            g = pow(int(a) % p, -1, p)
            alpha, beta, gamma = (int(x)*g % p for x in (d, e, c))
            for V, H in product(C, repeat=2):
                U, T = (V+(1-beta)*H) % p, ((1-alpha)*V+gamma*H) % p
                if U in C and T in C and (V or H):
                    return possible_alignments, True
    return possible_alignments, False


def double(P):
    x, y = P
    m = 3*x*x/(2*y)
    X = m*m-2*x
    return X, m*(x-X)-y


def add(P, T):
    x, y = P
    X, Y = T
    m = (y-Y)/(x-X)
    z = m*m-x-X
    return z, m*(x-z)-y


def main():
    for z in range(17, 61):
        a,b = torus(z)
        A,B = tuple(x**3 for x in a), tuple(x**3 for x in b)
        assert lam(A) == lam(B) != 0 and sorted(a) != sorted(b)
        assert a[0]*a[1] == b[0]*b[1] and A[0]+A[1]-A[2] == B[0]+B[1]-B[2]
    for t in (Q(19, 10), Q(2), Q(21, 10)):
        a,b = reflection(t)
        A,B = tuple(x**3 for x in a), tuple(x**3 for x in b)
        assert min(a+b) > 0 and sorted(a) != sorted(b)
        assert lam(A) == lam(B) != 0 and e_values(A, B)[2] == 0
    for p in (37,):
        disjoint, adjacent = [], []
        for j in range(p):
            a, b = torus(j)
            if any(x % p == 0 for x in (*a, *b)):
                continue
            A,B = tuple(x**3 % p for x in a), tuple(x**3 % p for x in b)
            if not can_reduce_compatibly(p, a, b):
                disjoint.append(j)
            n, ok = genus10_reduction(p, A, B)
            assert n
            if not ok:
                adjacent.append(j)
        print(p, "no disjoint lift", disjoint, "no adjacent eight-cube lift", adjacent)
        assert 3 in disjoint and 3 in adjacent
    a,b = reflection(Q(0))
    p = 13
    ar, br = (tuple(x.numerator*pow(x.denominator,-1,p) % p for x in line) for line in (a,b))
    A,B = (tuple(x**3 % p for x in line) for line in (ar, br))
    assert (A,B) == ((5,5,8),(5,5,12))
    assert not can_reduce_compatibly(p, ar, br)
    assert genus10_reduction(p, A, B) == (0,False)
    print("reflection at 0 mod 13 has neither type of lift")
    P = (Q(84), Q(756))
    duo = double(P)
    triple_P = add(P, duo)
    five = add(P, double(duo))
    print("E_7 fivefold abscissa",five[0])
    assert five[0].denominator != 1
    x, y = (Q(1), Q(17,38), Q(65882,40049)), (Q(2), Q(73,38), Q(90271,40049))
    assert all(v**3-u**3 == 7 for u,v in zip(x,y))
    R = (x, x, y)
    a, b = triple(R, (0,1,2)), triple(R, (1,2,0))
    assert sorted(a) != sorted(b) and lam(tuple(v**3 for v in a)) == lam(tuple(v**3 for v in b))
    print("elliptic lift example", R, "distinct pair shapes", a, b)


if __name__ == "__main__":
    main()
