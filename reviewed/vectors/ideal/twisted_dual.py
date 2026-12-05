"""Discriminant of the twisted grids of the conic family (one rational row, two conjugate rows over Q(i)).

A rational cube grid with a full zero-class row is dual (zeroaxis/REPORT.md section 2) to a grid over K = Q(sqrt D)
with rows (r_j^3), (xi_j^3), (conj xi_j^3) whose own discriminant is a rational square.  The conic family
  Z_j = 2 S^2 - y_j^2,  M_j = S (S + i y_j),  N_j = S (S - i y_j),   y_0 + y_1 + y_2 = 0,  e_2(y) = -3 S^2
gives grids of exactly this row type over Q(i).  Question: is their discriminant D' ever a rational square, and
how does its square class move?  Exact integer arithmetic.  Run: python3 -I twisted_dual.py
"""
from math import isqrt, gcd
from fractions import Fraction

def sqfree_part(n):
    s = 1 if n > 0 else -1; n = abs(n); out = 1; p = 2
    while p * p <= n and p < 200000:
        e = 0
        while n % p == 0: n //= p; e += 1
        if e % 2: out *= p
        p += 1
    r = isqrt(n)
    return s * out * (1 if r * r == n else n)

def cmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def ccube(a): return cmul(a, cmul(a, a))

def disc(S, y):
    Z = [2*S*S - t*t for t in y]
    M = [(S*S, S*t) for t in y]
    k = ccube(M[0]); kappa = (k[0] - Z[0]**3, k[1])                   # shift of the conjugate rows
    for j in range(3):
        c = ccube(M[j]); assert (c[0] - Z[j]**3, c[1]) == kappa, "not additive"
    # P' = (0, kappa, conj kappa), Q'_j = -Z_j^3 ; g - f = S' T^2 - E2 T + E3 with rational coefficients
    P = [(0, 0), kappa, (kappa[0], -kappa[1])]
    Q = [-z**3 for z in Z]
    sP = 2*kappa[0]; e2P = kappa[0]**2 + kappa[1]**2; e3P = 0
    sQ = sum(Q); e2Q = Q[0]*Q[1] + Q[0]*Q[2] + Q[1]*Q[2]; e3Q = Q[0]*Q[1]*Q[2]
    Sp = sP - sQ; E2 = e2Q - e2P; E3 = e3P - e3Q
    return Z, Sp, E2*E2 - 4*Sp*E3

found = 0; classes = {}
for S in range(1, 60):
    for a in range(-400, 401):
        for b in range(a, 401):
            c = -a - b
            if c < b: continue
            if a*b + a*c + b*c != -3*S*S: continue
            if gcd(gcd(a, b), S) != 1: continue
            Z, Sp, D = disc(S, (a, b, c))
            if 0 in Z or len({abs(z) for z in Z}) < 3: continue
            found += 1
            sf = sqfree_part(D)
            classes[sf] = classes.get(sf, 0) + 1
            if found <= 6 or sf == 1:
                print("S", S, "y", (a, b, c), "rational row", Z, "D' =", D, "squarefree part", sf)
print("twisted grids examined:", found, "| D' a rational square:", classes.get(1, 0), "| distinct square classes:", len(classes))
print("most frequent square classes:", sorted(classes.items(), key=lambda t: -t[1])[:8])
