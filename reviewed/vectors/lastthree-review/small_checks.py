"""Referee: (1) the 7-adic direction table from the two digit matrices; (2) primes where lambda(a^3,b^3,c^3) misses a nonzero residue."""
from itertools import product
inv = lambda a, p=7: pow(a, -1, p)
for d, M in ((181, ((3, 5), (6, 0))), (199, ((4, 6), (5, 1)))):
    out = []
    for i, j in [(k, 1) for k in range(7)] + [(1, 0)]:
        r = (M[0][0] * i + M[0][1] * j) % 7
        s = (M[1][0] * i + M[1][1] * j) % 7
        if s == 0:
            out.append(((i, j), 'deep'))
            continue
        delta = 4 * s * s * inv(27 % 7) * (9 * r * r * inv(4) + s * s) ** 2 % 7
        out.append(((i, j), 'allowed' if delta == d % 7 else f'unit {delta}'))
    print(d, 'd mod 7 =', d % 7, out)
def primes(n):
    return [p for p in range(5, n) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
miss = {}
for p in primes(400):
    cubes = sorted({pow(a, 3, p) for a in range(p)})
    vals = set()
    for A in cubes:
        for B in cubes:
            for C in cubes:
                vals.add(((A + B - C) ** 2 - 4 * A * B) % p)
    m = sorted(set(range(1, p)) - vals)
    if m:
        miss[p] = m
print('primes 5 <= p < 400 where lambda(a^3,b^3,c^3) misses a nonzero residue:', miss)
