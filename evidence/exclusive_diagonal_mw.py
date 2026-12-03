"""Certificates of ExclusiveDiagonalMW.lean for the class (7,1,8), recomputed in pure Python.

E: y^2 = x^3 + 784, G = (-7, 21), T = (0, 28). Prints the orders of G mod 5 and 163, the allowed
reductions, the sieve survivors modulo (78, 3), the row-ratio lists U_5 and U_163, the group orders
and the saturation certificates at 2, 3 and 13 (primes 5, 17 and 43)."""
H, K = 152551, 8727992
def inv(a, l): return pow(a % l, l - 2, l)
def addN(l, P, Q):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and y1 == (l - y2) % l: return None
    if x1 == x2: lam = 3 * x1 * x1 * inv(2 * y1, l) % l
    else: lam = (y1 + l - y2) * inv(x1 + l - x2, l) % l
    x3 = (lam * lam + 2 * l - x1 - x2) % l
    return (x3, (l - (lam * (x3 + l - x1) + y1) % l) % l)
def negN(l, P): return None if P is None else (P[0], (l - P[1]) % l)
def projN(l, v, q): return l if q % l == 0 else v * inv(q, l) % l
def rowLocal(l):
    roots = {}
    for b in range(l): roots.setdefault(b ** 3 % l, []).append(b)
    us = set()
    for a in range(l):
        for w in range(l):
            if a == 0 and w == 0: continue
            for b in roots.get((a**3 + H * w**3) % l, []):
                for c in roots.get((a**3 + K * w**3) % l, []):
                    if a == 0 and b == 0 or b == 0 and c == 0 or a == 0 and c == 0: continue
                    d1, d3 = (b + l - a) % l, (c + l - a) % l
                    if (d1, d3) != (0, 0): us.add(projN(l, d3, d1))
                    else: us.add(projN(l, K * (a*a + a*b + b*b), H * (a*a + a*c + c*c)))
    return us
def allowedE(l):
    U = rowLocal(l)
    A = set()
    if 0 in U: A.add(None)                       # l | P2
    for s in range(l):
        for r in range(l):
            if (r ** 3 - 8 + 7 * s ** 3) % l: continue
            if projN(l, 8, 7 * s ** 3) in U:
                A.add(((l - 7 * s * r % l) % l, (49 * s ** 3 + l - 28) % l))
    return A
def table(l, g):
    t = [None]
    while True:
        n = addN(l, t[-1], g)
        if n is None: return t
        t.append(n)
res = {}
for l in (5, 163):
    g = ((-7) % l, 21 % l); T = (0, 28 % l)
    tab = table(l, g); N = len(tab)
    Ts = [None, T, addN(l, T, T)]
    A = allowedE(l)
    # check table closure facts
    assert all(addN(l, tab[k], g) == tab[(k + 1) % N] for k in range(N))
    assert all(addN(l, tab[k], negN(l, g)) == tab[(k - 1) % N] for k in range(N))
    assert addN(l, Ts[2], T) is None
    res[l] = (N, tab, Ts, A)
    print(l, "order", N, "allowed points", len(A), "rowLocal", len(rowLocal(l)))
M = 78
surv = [(m, t) for m in range(M) for t in range(3)
        if all(addN(l, res[l][1][m % res[l][0]], res[l][2][t]) in res[l][3] for l in (5, 163))]
print("survivors", surv)
print('U5', sorted(rowLocal(5)), 'U163', sorted(rowLocal(163)))
from math import lcm, isqrt
def pts(l): return [None] + [(x, y) for x in range(l) for y in range(l) if (y*y - x**3 - 784) % l == 0]
def mul(l, P, k):
    R = None
    for _ in range(k): R = addN(l, R, P)
    return R
def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
E = 1
for l in (5, 163):
    n = len(pts(l)); E = lcm(E, n); print(l, "#E", n, factor(n))
print("exponent bound E =", E, factor(E))
# saturation certificates: for each prime p | E, nontrivial classes (i mod p, j) need a prime ell where i*G+j*T not in p*E(F_ell)
G, T = (-7, 21), (0, 28)
good = [l for l in range(5, 400) if all(l % d for d in range(2, isqrt(l) + 1)) and (6 * 7 * 152551 * 8727992 * 8575441) % l]
for p in factor(E):
    classes = [(i, j) for i in range(p) for j in range(3) if not (i == 0 and (p != 3 or j == 0))]
    need = set(classes); cert = {}
    for l in good:
        P = pts(l); pE = {mul(l, X, p) for X in P}
        g = ((-7) % l, 21 % l); t = (0, 28 % l)
        for (i, j) in list(need):
            Y = addN(l, mul(l, g, i), mul(l, t, j))
            if Y not in pE: cert[(i, j)] = l; need.discard((i, j))
        if not need: break
    print("p =", p, "classes", len(classes), "certified by primes", sorted(set(cert.values())), "uncertified", sorted(need))
