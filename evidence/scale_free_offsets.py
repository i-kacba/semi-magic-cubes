"""Cube-class restrictions on the scale of the eight-cube gap ratios (pilot for ScaleFreeOffsets.lean).

Grid: y_ij^3 = y_00^3 + M*a_i + N*b_j, a = (0, V1, V1+V2), b = (0, H1, H1+H2).
Common scale: M = N = L. Modulo a split prime p, L = c*u^3 with u != 0 is impossible when no
translate t + c*(a_i + b_j) is a cube for all nine cells. Prints the Lean tables, the independent
axis scan, and the smallest multiplier k with L = prod(full primes) * k passing every partial
restriction (a script fact, not formalized).
"""
from math import gcd

H1, H2, V1, V2 = 240597, 1147627, 4118877, 231536907
A = [0, V1, V1 + V2]
B = [0, H1, H1 + H2]


def primes(n):
    return [p for p in range(2, n) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def setup(p):
    cubes = bytearray(p)
    for x in range(p):
        cubes[x ** 3 % p] = 1
    nc = next(r for r in range(2, p) if not cubes[r])
    return cubes, [1, nc, nc * nc % p]


def alive(p, cubes, a, b, c, m):
    s = [(c * x + m * y) % p for x in a for y in b]
    return any(all(cubes[(t + o) % p] for o in s) for t in range(p))


full, cube, other = [], [], {}
for p in primes(434):
    if p % 3 != 1:
        continue
    cubes, reps = setup(p)
    ex = [c for c in reps if not alive(p, cubes, A, B, c, c)]
    pairs = [(c, pow(c, p - 2, p)) for c in reps]
    if len(ex) == 3:
        full.append((p, pairs))
    elif ex == reps[1:]:
        cube.append((p, pairs[1:]))
    elif ex:
        other[p] = ex
print("fullTable =", full)
print("cubeTable =", cube)
print("other partial exclusions =", other)

g = gcd(V1, V2)
A2 = [0, V1 // g, (V1 + V2) // g]
print("primitive column pattern:", V1 // g, V2 // g, "gcd", g)
dead = []
for p in primes(4000):
    if p % 3 != 1:
        continue
    cubes, reps = setup(p)
    if not any(alive(p, cubes, A2, B, c, m) for c in reps for m in range(1, p)):
        dead.append(p)
print("independent axis scales, primes with every (class, ratio) excluded below 4000:", dead)

P = 1
for p, _ in full:
    P *= p
bad = {}
for p in list(other) + [q for q, _ in cube]:
    cubes, reps = setup(p)
    ex = [c for c in reps if not alive(p, cubes, A, B, c, c)]
    bad[p] = {c * x ** 3 % p for c in ex for x in range(1, p)}
k = 1
while not all((P * k) % p == 0 or (P * k) % p not in v for p, v in bad.items()):
    k += 1
print("product of full primes:", P)
print("smallest k with P*k passing all partial restrictions:", k)
