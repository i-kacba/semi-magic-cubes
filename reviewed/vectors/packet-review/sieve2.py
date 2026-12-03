"""Independent packet sieve: ordinate lookup y_h = (-k - y_i y_j)/(y_i + y_j) mod p.
Different formulation and primes from census.py. Usage: python3 sieve2.py d"""
import csv, sys
from fractions import Fraction as F
from math import isqrt

def isprime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    dd, s = n-1, 0
    while dd % 2 == 0: dd//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, dd, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def ec_add(P, Q, k, p):
    if P is None: return Q
    if Q is None: return P
    (x1,y1),(x2,y2) = P,Q
    if x1 == x2:
        if (y1+y2) % p == 0: return None
        lam = 3*x1*x1 * pow(2*y1, -1, p) % p
    else:
        lam = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)

def red(P, p):
    x, y = F(P[0]), F(P[1])
    assert x.denominator % p and y.denominator % p
    return (x.numerator*pow(x.denominator,-1,p) % p, y.numerator*pow(y.denominator,-1,p) % p)

def torsion(k):
    T = [None]
    c = round(abs(k) ** (1/3)) * (1 if k < 0 else -1)
    for x in range(c-2, c+3):
        if x**3 == -k: T.append((x, 0))
    if k > 0 and isqrt(k)**2 == k: T += [(0, isqrt(k)), (0, -isqrt(k))]
    return T

def points_mod(G, T, N, k, p):
    g = red(G, p); mult = [None]
    for _ in range(N): mult.append(ec_add(mult[-1], g, k, p))
    out = []
    for n in range(-N, N+1):
        if n == 0: continue
        base = mult[n] if n > 0 else (None if mult[-n] is None else (mult[-n][0], -mult[-n][1] % p))
        for t in T:
            Q = ec_add(base, None if t is None else red(t, p), k, p)
            if Q is None or Q[0] == 0: return None
            out.append(Q)
    return out

def good_prime(start, G, T, N, k):
    p = start
    while True:
        p += 1
        if isprime(p) and k % p and F(G[0]).denominator % p:
            pts = points_mod(G, T, N, k, p)
            if pts is not None: return p, pts

def main():
    d = int(sys.argv[1]); k = 16*d
    row = next(r for r in csv.DictReader(open('../packet/certificates.csv')) if int(r['d']) == d)
    G = (F(row['Gx']), F(row['Gy'])); N = int(row['max_abs_n'])
    assert G[1]**2 == G[0]**3 + k
    T = torsion(k); assert len(T) == int(row['torsion_order'])
    p, P = good_prime(3_000_000_000 + 7919*abs(d), G, T, N, k)
    q, Q = good_prime(p + 7_000_000, G, T, N, k)
    r, R = good_prime(q + 7_000_000, G, T, N, k)
    byy = {}
    for h, (x, y) in enumerate(P): byy.setdefault(y, []).append(h)
    M = len(P); first = []; kp = (-k) % p
    for i in range(M):
        yi = P[i][1]
        for j in range(i+1, M):
            s = (yi + P[j][1]) % p
            if s == 0: continue          # would need x_i = 0 mod p, excluded by prime choice
            yh = (kp - yi*P[j][1]) * pow(s, -1, p) % p
            for h in byy.get(yh, ()):
                if h > j: first.append((i, j, h))
    second = [t for t in first if (sum(Q[a][1]*Q[b][1] for a, b in ((t[0],t[1]),(t[0],t[2]),(t[1],t[2]))) + k) % q == 0]
    third = [t for t in second if (sum(R[a][1]*R[b][1] for a, b in ((t[0],t[1]),(t[0],t[2]),(t[1],t[2]))) + k) % r == 0]
    print(f"d={d} N={N} |T|={len(T)} points={M} p={p} q={q} r={r} mod_p={len(first)} mod_pq={len(second)} mod_pqr={len(third)}", flush=True)

main()
