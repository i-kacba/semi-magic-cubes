"""Coefficient classes of A*P0^3 + B*P1^3 = C*P2^3 for the scale-133 rows (H = 152551, K = 8727992).

Run: python3 -B exclusive_diagonal_sieve.py   (pure Python, a few seconds)
Prints the 60 triples passing the diagonal tests, the 44 with 3 not dividing ABC, the map to the
seven classes of fixed_seed_descent.py, and the local test of RowSlopeSquare.disc."""
from math import gcd

H, K = 152551, 8727992
SPLIT = (7, 13, 19, 31, 37, 61, 151, 631)
README7 = [(1, 151, 26), (7, 1, 1), (7, 49, 7), (31, 151, 182), (37, 1, 38), (4921, 1, 1),
           (152551, 8575441, 1090999)]


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return sorted(ds)


def cube_eq(l, x, y):
    e = (l - 1) // 3
    return pow(x, e, l) == pow(y, e, l)


def split_ok(A, B, C):
    return all((A % l or cube_eq(l, B, C)) and (B % l or cube_eq(l, A, C)) and (C % l or cube_eq(l, A, B))
               for l in SPLIT)


def diagonal_ok(A, B, C):
    return (gcd(A, B) == 1 and gcd(A, C) == 1 and gcd(B, C) == 1 and (A + B - C) % 18 == 0
            and split_ok(A, B, C))


def cls(t):
    """Projective class of (A:B:C) modulo cubes: exponents of B/A and C/A mod 3."""
    A, B, C = t
    def ratio(x, y):
        fx, fy = factor(x), factor(y)
        return tuple(sorted((p, (fx.get(p, 0) - fy.get(p, 0)) % 3) for p in set(fx) | set(fy)
                            if (fx.get(p, 0) - fy.get(p, 0)) % 3))
    return ratio(B, A), ratio(C, A)


def disc(q, v):
    return 12 * H * K * v * q * (v - q) ** 2 - 3 * (H * v * v - K * q * q) ** 2


def disc_local_ok(t, l, e):
    """Residues mod l^e: diagonal, coprime terms, P odd / = 1 mod 3 / prime to inert l, disc a square."""
    A, B, C = t
    m = l ** e
    allowed = [x for x in range(m) if (x % 2 if l == 2 else x % 3 == 1 if l == 3 else x % l if l % 3 == 2 else True)]
    squares = {x * x % m for x in range(m)}
    roots = {}
    for x in allowed:
        roots.setdefault(B * x ** 3 % m, []).append(x)
    for x0 in allowed:
        for x2 in allowed:
            q, v = A * x0 ** 3, C * x2 ** 3
            for x1 in roots.get((v - q) % m, []):
                if sum(1 for s in (q, B * x1 ** 3, v) if s % l == 0) >= 2:
                    continue
                if disc(q, v) % m in squares:
                    return True
    return False


DA, DB, DC = divisors(3 * H), divisors(3 * (K - H)), divisors(3 * K)
ALL = [(a, b, c) for a in DA for b in DB for c in DC]
S60 = [t for t in ALL if diagonal_ok(*t)]
S44 = [t for t in S60 if t[0] * t[1] * t[2] % 3]

if __name__ == "__main__":
    print("divisor triples", len(DA), "*", len(DB), "*", len(DC), "=", len(ALL))
    print("diagonal tests (coprime, A+B=C mod 18, split cube ratios):", len(S60))
    print("and 3 not dividing ABC:", len(S44))
    print("all 44 have v2(C) in {1,3}:", all(t[2] % 4 == 2 or t[2] % 16 == 8 for t in S44))
    print("the 16 extra all have 3 | ABC:", all(t[0] * t[1] * t[2] % 3 == 0 for t in S60 if t not in S44))
    old = {cls(t): t for t in README7}
    assert len(old) == 7
    for t in S44:
        print(t, "<- README", old.get(cls(t), "-"))
    print("README classes found among the 44:", sum(1 for t in S44 if cls(t) in old))
    moduli = [(2, 5), (3, 4), (5, 2), (7, 2), (11, 2), (13, 2), (17, 1), (19, 2), (23, 1), (29, 1), (31, 2),
              (37, 2), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 2), (67, 1), (71, 1), (73, 1)]
    killed = [t for t in S44 if not all(disc_local_ok(t, l, e) for l, e in moduli)]
    print("disc-square local test kills", len(killed), "of 44 at moduli", moduli)
