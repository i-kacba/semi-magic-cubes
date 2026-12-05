"""Independent re-implementation of the two-prime sieve of ../packet/REPORT.md section 5 for torsion-free classes.

For a class d with certified generator G and index cap N (read from ../packet/certificates.csv), list all
nG, 0 < |n| <= N, modulo a prime p with 16d a square mod p, and find all triples of indices with pairwise
different absolute values whose points satisfy y1 y2 + y1 y3 + y2 y3 = -16 d (mod p).  Survivors are tested
at a second prime.  Own curve arithmetic, own primes, direct use of the packet relation (not the product form).
Run: nice -n 19 python3 -I packet_sieve_check.py d1 d2 ...
"""
import csv, sys
from collections import defaultdict

def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def multiples(G, k, p, N):
    """y-coordinates of nG mod p for n = 1..N on y^2 = x^3 + k; None if some multiple is not affine."""
    def add(P, Q):
        (x1, y1), (x2, y2) = P, Q
        if x1 == x2:
            if (y1 + y2) % p == 0: return None
            lam = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)
    out = []; P = (G[0] % p, G[1] % p)
    for n in range(1, N + 1):
        out.append(P[1])
        if n < N:
            P = add(P, (G[0] % p, G[1] % p))
            if P is None: return None
    return out

def triples_at(d, G, N, p, restrict=None):
    k = 16 * d % p
    ys = multiples(G, k, p, N)
    if ys is None: return None
    val = {}
    for n in range(1, N + 1):
        val[n] = ys[n - 1]; val[-n] = (-ys[n - 1]) % p
    if restrict is not None:
        return [t for t in restrict if (val[t[0]]*val[t[1]] + val[t[0]]*val[t[2]] + val[t[1]]*val[t[2]] + k) % p == 0]
    byy = defaultdict(list)
    for n, y in val.items(): byy[y].append(n)
    found = set(); idx = sorted(val)
    for i, a in enumerate(idx):
        ya = val[a]
        for b in idx[i + 1:]:
            if abs(b) == abs(a): continue
            yb = val[b]; s = (ya + yb) % p
            if s == 0: continue
            yc = (-(k + ya * yb)) * pow(s, -1, p) % p          # y_c (y_a + y_b) = -k - y_a y_b
            for c in byy.get(yc, ()):
                if abs(c) not in (abs(a), abs(b)): found.add(tuple(sorted((a, b, c))))
    return sorted(found)

cert = {int(r['d']): r for r in csv.DictReader(open('../packet/certificates.csv'))}
for d in map(int, sys.argv[1:]):
    r = cert[d]
    if int(r['torsion_order']) != 1: print("d", d, "has torsion; skipped"); continue
    G = (int(r['Gx']), int(r['Gy'])); N = int(r['max_abs_n'])
    assert (G[1]**2 - G[0]**3 - 16*d) == 0
    p = 2 * 10**9 + 1; surv = None; used = []
    while len(used) < 2:
        p += 2
        if not is_prime(p): continue
        t = triples_at(d, G, N, p, surv)
        if t is None: continue
        surv = t; used.append(p)
    print("d", d, "G", G, "cap", N, "primes", used, "survivors after second prime:", len(surv))
