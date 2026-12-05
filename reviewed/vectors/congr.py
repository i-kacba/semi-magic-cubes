import sys, math
from collections import Counter
path = sys.argv[1]
B = 20000
cubes = {n**3: n for n in range(1, 3*B)}
xs3 = [x**3 for x in range(1, B+1)]
def pf(n):
    n = abs(n); f = []; p = 2
    while p*p <= n:
        if n % p == 0:
            f.append(p)
            while n % p == 0: n //= p
        p += 1 if p == 2 else 2
    if n > 1: f.append(n)
    return f
tot = 0; withG = 0; good = Counter(); bad = Counter(); goodseeds = []
for line in open(path):
    p, q = map(int, line.split())
    tri = []
    for x3 in xs3:
        y = cubes.get(x3 + p)
        if y is None: continue
        z = cubes.get(x3 + q)
        if z is None: continue
        tri.append((cubes[x3], y, z))
    (x0, y0, z0), (x1, y1, z1) = sorted(tri)
    tot += 1
    G = math.gcd(math.gcd(x1 - x0, y1 - y0), z1 - z0)
    if G == 1: continue
    withG += 1
    M = 6 * p * q * (q - p)
    gp = [r for r in pf(G) if M % r != 0]
    for r in pf(G):
        (bad if M % r == 0 else good)[r] += 1
    if gp: goodseeds.append((p, q, (x0, y0, z0), (x1, y1, z1), G, gp))
print("seeds", tot, "with G>1:", withG)
print("prime factors of G that divide 6pq(q-p):", sum(bad.values()), "top", bad.most_common(8))
print("prime factors of G that are GOOD primes:", sum(good.values()), "top", good.most_common(12))
print("seeds having a good prime in G:", len(goodseeds))
for s in goodseeds[:8]: print("  ", s)
