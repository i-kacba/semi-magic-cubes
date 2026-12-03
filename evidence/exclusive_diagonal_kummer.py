"""Exploration for ExclusiveDiagonalKummer.lean, class (7,1,8) on E: y^2 = x^3 + 784.

1. kappa(P) = v_7(y - 28) mod 3 is additive on exact rational multiples n*G + t*T.
2. A sieve using only 3-adic information (Q = n G + t T mod 3^k E(Q), as Weak3 would give,
   with the Kummer congruence n + 2t = 1 mod 3) does not close: at each good prime l the
   reduction is only known on the 3-primary part m * E(F_l), #E(F_l) = 3^j m. The class of -T
   survives at every level. Contrast: with 2- and 3-adic information (mod 72) sieve72 closes.
Exploratory only; the Lean file proves the theorems."""
from fractions import Fraction as Fr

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

def mul(l, P, k):
    R = None
    for _ in range(k): R = addN(l, R, P)
    return R

def pts(l):
    return [None] + [(x, y) for x in range(l) for y in range(l) if (y * y - x ** 3 - 784) % l == 0]

def projN(l, v, q): return l if q % l == 0 else v * inv(q, l) % l

def rowLocal(l):
    """Ratios [c-a : b-a] mod l over all row residues (a, w) != (0, 0)."""
    roots = {}
    for b in range(l): roots.setdefault(b ** 3 % l, []).append(b)
    us = set()
    for a in range(l):
        for w in range(l):
            if a == 0 and w == 0: continue
            for b in roots.get((a ** 3 + H * w ** 3) % l, []):
                for c in roots.get((a ** 3 + K * w ** 3) % l, []):
                    if a == 0 and b == 0 or b == 0 and c == 0 or a == 0 and c == 0: continue
                    d1, d3 = (b + l - a) % l, (c + l - a) % l
                    if (d1, d3) != (0, 0): us.add(projN(l, d3, d1))
                    else: us.add(projN(l, K * (a * a + a * b + b * b), H * (a * a + a * c + c * c)))
    return us

def allowedE(l):
    """Possible reductions of Q = (-7 P0 P1 / P2^2, 49 P0^3 / P2^3 - 28) given the row ratios."""
    U = rowLocal(l)
    A = {None} if 0 in U else set()
    for s in range(l):
        for r in range(l):
            if (r ** 3 - 8 + 7 * s ** 3) % l == 0 and projN(l, 8, 7 * s ** 3) in U:
                A.add(((l - 7 * s * r % l) % l, (49 * s ** 3 + l - 28) % l))
    return A


def mul(l, P, k):
    R, B = None, P
    while k:
        if k & 1: R = addN(l, R, B)
        B = addN(l, B, B); k >>= 1
    return R

def addQ(P, Q):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and y1 == -y2: return None
    lam = 3 * x1 * x1 / (2 * y1) if x1 == x2 else (y1 - y2) / (x1 - x2)
    x3 = lam * lam - x1 - x2
    return (x3, -(lam * (x3 - x1) + y1))

def v7(q):
    q = Fr(q); n, d, v = q.numerator, q.denominator, 0
    while n % 7 == 0: n //= 7; v += 1
    while d % 7 == 0: d //= 7; v -= 1
    return v

def kap(P):
    if P is None: return 0
    return 2 if P[1] == 28 else v7(P[1] - 28) % 3

G, T = (Fr(-7), Fr(21)), (Fr(0), Fr(28))
ok = True
for n in range(-6, 7):
    for t in range(3):
        P = None
        for _ in range(abs(n)): P = addQ(P, G if n > 0 else (G[0], -G[1]))
        for _ in range(t): P = addQ(P, T)
        ok &= kap(P) == (n + 2 * t) % 3
print("kappa(nG + tT) = n + 2t mod 3 for |n| <= 6, t < 3:", ok)

def primes(n): return [p for p in range(2, n) if all(p % q for q in range(2, int(p ** .5) + 1))]
def v3(n):
    j = 0
    while n % 3 == 0: n //= 3; j += 1
    return j
data = []
for l in primes(400):
    if l in (2, 3, 7) or H % l == 0 or K % l == 0: continue
    P = pts(l); N = len(P); j = v3(N); m = N // 3 ** j
    if j == 0: continue
    mA = {mul(l, X, m) for X in allowedE(l)}
    data.append((l, j, m, mA, ((-7) % l, 21 % l), (0, 28 % l)))
print("good primes < 400 with 3 | #E(F_l):", len(data))
for k in range(1, 8):
    surv = [(n, s) for n in range(3 ** k) for s in range(3) if (n + 2 * s) % 3 == 1 and all(
        addN(l, mul(l, g, n * m), mul(l, t, s * m)) in mA for (l, j, m, mA, g, t) in data if j <= k)]
    print(f"3-adic sieve mod 3^{k}: {len(surv)} survivors; (0, 2) (= -T) survives: {(0, 2) in surv}")
