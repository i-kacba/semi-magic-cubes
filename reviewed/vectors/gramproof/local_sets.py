"""2-adic and 3-adic residual terms of the Gram formula, exactly (rational multiples of log p).

For a primitive line and p in {2,3}, pair i (marks j,k; third coefficient i):
  delta_p(i)  = mu_i(p) - 2 x_{p,i}                   (units of log p)
  Xi_p(Q)     = exact 2-/3-adic correction of a point with t-coordinate t(Q)
  R_p(i)      = delta_p(i) log p + Xi_p(S_i) - Xi_p(P_j) - Xi_p(P_k)
and the diagonal correction Xi_p(P_i).  We sample lines with rich p-adic structure, record the
p-adic class of D (so that lines in the class d are those with D in d*Q_p^{*6}) and print the
observed value sets: universally, and for d = 68, 181, 199.
"""
import random, sys
from fractions import Fraction as Fr
from math import gcd
from collections import defaultdict
sys.path.insert(0, '.')
import gen_lines as G

def v(n, p):
    if n == 0: return 10**6
    e = 0
    while n % p == 0: n //= p; e += 1
    return e

def vq(x, p):  # valuation of a Fraction
    return v(x.numerator, p) - v(x.denominator, p)

def xi2(t):   # units of log 2 (as Fraction)
    if t == 0: return Fr(0)
    w = vq(t, 2)
    return Fr(1, 3) if w <= 0 else (Fr(1, 6) if w == 1 else Fr(0))

def xi3(t):   # units of log 3
    if t == 0 or vq(t, 3) != 0: return Fr(0)
    m = vq(t + 1, 3)
    return Fr(0) if m == 0 else (Fr(-1, 6) if m == 1 else Fr(-1, 4))

def D_(a, b, c): return (a**3 - b**3 - c**3)**2 - 4 * b**3 * c**3
def N_(a, b, c): return (a*a + a*b + b*b)**2 - c**3 * (a + b)
J = [1, 2, 0]; K = [2, 0, 1]

def local(a, b, c, p):
    co = [a, b, c]; D = D_(a, b, c); V = v(D, p); f = 2 if p == 2 else 0
    vv = [v(x, p) for x in co]
    NN = [N_(b, c, a), N_(c, a, b), N_(a, b, c)]
    e = [Fr(max(0, V - f - 3 * (vv[J[i]] + vv[K[i]])), 6) for i in range(3)]
    mu = [Fr(min(f + 3 * (vv[K[i]] + vv[i]), V) + min(f + 3 * (vv[i] + vv[J[i]]), V)
             - min(f + 3 * v(NN[i], p), 6 * vv[i] + V), 6) for i in range(3)]
    k = min(e); x = [ei - k for ei in e]
    t = [Fr(4 * (co[J[i]] * co[K[i]])**3, D) for i in range(3)]
    tS = [Fr(4 * NN[i]**3, co[i]**6 * D) for i in range(3)]
    xi = xi2 if p == 2 else xi3
    unit = D // p**V
    cls = (V % 6, unit % (8 if p == 2 else 9))
    rows = []
    for i in range(3):
        delta = mu[i] - 2 * x[i]
        R = (delta, xi(tS[i]) - xi(t[J[i]]) - xi(t[K[i]]))
        rows.append((delta, R, xi(t[i]), x[i], k))
    trop = sum(ei == k for ei in e) >= 2
    return cls, rows, trop

def sample(p, rng):
    kind = rng.random()
    if kind < 0.25:
        S = p**rng.randint(1, 12)
        a, b, c = (rng.randint(-S, S) for _ in range(3))
    elif kind < 0.5:
        a, b, c = (rng.choice([-1, 1]) * p**rng.choice([0, 0, 0, 1, 2, 3, 5]) * rng.randint(1, 10**6) for _ in range(3))
    elif kind < 0.8:
        x = rng.randint(1, 5); gam = rng.randint(1, 3 * x + 2)
        a, b, c, M = G.local_onepole(p, x, gam, 1, rng)
        a, b, c = G.crt_lift([(p, M, a, b, c)], 10**rng.choice([3, 8, 20]), rng)
    elif kind < 0.9 and p == 2:
        a, b, c, M = G.local_threepole(2, rng.randint(1, 3), rng.randint(1, 3), 1, rng)
        a, b, c = G.crt_lift([(p, M, a, b, c)], 10**rng.choice([3, 8, 20]), rng)
    elif p == 3:
        a, b, c, M = G.deep3_uneq(rng, M=rng.choice([8, 12]))
        a, b, c = G.crt_lift([(p, M, a, b, c)], 10**rng.choice([3, 8, 20]), rng)
    else:
        a, b, c = (rng.randint(-10**4, 10**4) for _ in range(3))
    perm = rng.choice([(0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 2)])
    w = (a, b, c); a, b, c = w[perm[0]], w[perm[1]], w[perm[2]]
    g = gcd(a, gcd(b, c))
    if g == 0: return None
    a, b, c = a // g, b // g, c // g
    if a * b * c == 0 or D_(a, b, c) == 0: return None
    return a, b, c

CLASS = {2: {'68': (2, 1), '181': (0, 5), '199': (0, 7)}, 3: {'68': (0, 5), '181': (0, 1), '199': (0, 1)}}

if __name__ == '__main__':
    rng = random.Random(7); n = int(sys.argv[1])
    for p in (2, 3):
        sets = defaultdict(lambda: defaultdict(set)); tropfail = 0; count = defaultdict(int)
        for _ in range(n):
            s = sample(p, rng)
            if s is None: continue
            cls, rows, trop = local(*s, p)
            tropfail += not trop
            keys = ['all'] + [d for d, c in CLASS[p].items() if c == cls]
            for key in keys:
                count[key] += 1
                for delta, R, xd, x, k in rows:
                    sets[key]['delta'].add(delta)
                    sets[key]['R'].add(R[0] + R[1] if p == 2 else None)   # placeholder, replaced below
                    sets[key]['Rpair'].add(R)
                    sets[key]['Xi_diag'].add(xd)
        print(f"p = {p}: sampled lines per key {dict(count)}, tropical failures {tropfail}")
        for key in ['all', '68', '181', '199']:
            if key not in sets: print(f"  {key}: no sampled line in this {p}-adic class"); continue
            S = sets[key]
            Rvals = sorted(set(float(d) * __import__('math').log(p) + float(x) * __import__('math').log(p) for d, x in S['Rpair']))
            print(f"  {key}: delta in {sorted(map(str, S['delta']))}")
            print(f"        Xi_p(mark) in {sorted(map(str, S['Xi_diag']))} (x log {p})")
            print(f"        (delta, dXi_p) pairs: {sorted((str(d), str(x)) for d, x in S['Rpair'])}")
            print(f"        R_p range: [{min(Rvals):.5f}, {max(Rvals):.5f}]  values {[round(r, 5) for r in Rvals]}")
