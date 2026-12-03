"""Compare point counts of w^3 = u(u+p)(u+q) with y^2 = x^3 + 16D^2 and y^2 = x^3 - 432D^2.

D = p*q*(q-p). At a split prime l of good reduction the projective cubic has three
points at infinity. Equal counts at all tested primes identify the isogeny class
(the two Mordell curves are 3-isogenous).
"""

PRIMES = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127]
GAP_PAIRS = [(152551, 8727992), (7, 19), (26, 124)]


def count_product_cubic(p, q, l):
    cubes = {}
    for w in range(l):
        cubes[w**3 % l] = cubes.get(w**3 % l, 0) + 1
    return sum(cubes.get(u * (u + p) * (u + q) % l, 0) for u in range(l)) + 3


def count_mordell(k, l):
    squares = {}
    for y in range(l):
        squares[y * y % l] = squares.get(y * y % l, 0) + 1
    return sum(squares.get((x**3 + k) % l, 0) for x in range(l)) + 1


for p, q in GAP_PAIRS:
    d = p * q * (q - p)
    used = [l for l in PRIMES if (6 * d) % l]
    for name, k in (("16*D^2", 16 * d * d), ("-432*D^2", -432 * d * d)):
        same = all(count_product_cubic(p, q, l) == count_mordell(k, l) for l in used)
        print(f"p={p} q={q} primes={used} y^2=x^3+{name}: counts agree={same}")
