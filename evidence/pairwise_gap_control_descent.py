"""Find points on x^3 + y^3 = D via the Z[zeta] descent x + zeta y = kappa (f + g zeta)^3.

kappa runs over products of zeta, lambda = 1 - zeta and the split prime factors of D (mod cubes);
(f, g) over a box.  A hit needs (x + y) * N(kappa) / D to be a rational cube.
"""
import sys, itertools, math
import numpy as np
from fractions import Fraction as F

def mul(a, b):  # (a0 + a1 z)(b0 + b1 z), z^2 = -1 - z
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0] - a[1]*b[1])

def norm(a):
    return a[0]*a[0] - a[0]*a[1] + a[1]*a[1]

def split_prime(p):
    for a in range(0, p + 1):
        for b in range(1, p + 1):
            if a*a - a*b + b*b == p:
                return (a, b)
    return None

def factor(n):
    d = {}; q = 2
    while q*q <= n:
        while n % q == 0: d[q] = d.get(q, 0) + 1; n //= q
        q += 1
    if n > 1: d[n] = d.get(n, 0) + 1
    return d

def icbrt(n):
    s = -1 if n < 0 else 1; n = abs(n)
    r = round(n ** (1/3))
    while r**3 > n: r -= 1
    while (r+1)**3 <= n: r += 1
    return s * r if r**3 == n else None

def search(D, B):
    gens = [(0, 1), (1, -1)]  # zeta, lambda
    for p in factor(D):
        if p % 3 == 1:
            pi = split_prime(p)
            gens.append(pi); gens.append((pi[0] - pi[1], -pi[1]))
    f = np.arange(-B, B + 1, dtype=object)
    fs, gs = np.meshgrid(np.arange(-B, B + 1), np.arange(-B, B + 1), indexing='ij')
    fs = fs.astype(np.int64); gs = gs.astype(np.int64)
    P = fs**3 + gs**3 - 3*fs*gs**2
    R = 3*fs**2*gs - 3*fs*gs**2
    for ex in itertools.product(range(3), repeat=len(gens)):
        k = (1, 0)
        for gen, e in zip(gens, ex):
            for _ in range(e): k = mul(k, gen)
        Nk = norm(k)
        s = (k[0] + k[1]) * P + (k[0] - 2*k[1]) * R          # x + y
        t = s.astype(np.float64) * float(Nk) * float(D)**2
        c = np.round(np.cbrt(t))
        cand = np.nonzero((np.abs(c**3 - t) <= 1e-9 * np.maximum(1, np.abs(t))) & (s != 0))
        for i, j in zip(*cand):
            fi, gi = int(fs[i, j]), int(gs[i, j])
            if math.gcd(fi, gi) != 1: continue
            Pi = fi**3 + gi**3 - 3*fi*gi**2; Ri = 3*fi**2*gi - 3*fi*gi**2
            x = k[0]*Pi - k[1]*Ri; y = k[0]*Ri + k[1]*Pi - k[1]*Ri
            num = (x**3 + y**3)
            # x^3 + y^3 = D z^3
            if num % D:
                q = F(num, D)
            else:
                q = F(num // D)
            zn = icbrt(q.numerator); zd = icbrt(q.denominator)
            if zn is None or zd is None or zn == 0: continue
            z = F(zn, zd)
            X, Y = F(x) / z, F(y) / z
            if X**3 + Y**3 == D and X != Y and X != 0 and Y != 0:
                yield (k, fi, gi, X, Y)

if __name__ == "__main__":
    D = int(sys.argv[1]); B = int(sys.argv[2])
    seen = 0
    for k, f, g, X, Y in search(D, B):
        print(D, "kappa", k, "f,g", f, g, "X", X, "Y", Y, flush=True)
        seen += 1
        if seen >= 3: break
    print("done", D, flush=True)
