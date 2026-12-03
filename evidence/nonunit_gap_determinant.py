"""Local sharpness of NonunitGapDeterminant.nonunitCredit at inert primes.

Samples additive cube grids over Z/p^N (p = 2 mod 3) with at least one nonunit root and
gcd of roots prime to p, computes the Lean credit (row, column and double-difference
permutation bounds over all orders, mixed entries e + e' at unit corners) and compares it
with v_p(det).  Also checks the identity v(y - x) + 2 min(v x, v y) = v(y^3 - x^3).

    python3 -I nonunit_gap_determinant.py [trials]
"""
import itertools
import random
import sys
from collections import Counter

N = 60
PERMS = list(itertools.permutations(range(3)))


def val(x, p):
    x %= p**N
    if x == 0:
        return N
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def cbrt(a, p):
    """The cube root in Z/p^N, or None when v(a) is not divisible by 3."""
    a %= p**N
    if a == 0:
        return 0
    s = val(a, p)
    if s % 3:
        return None
    u = a // p**s
    e = pow(3, -1, p**(N - 1) * (p - 1))
    return pow(u, e, p**N) * p**(s // 3) % p**N


def element(p):
    v = random.choice([0, 0, 0, 1, 2, 3])
    u = random.randrange(1, p**(N - v))
    while u % p == 0:
        u = random.randrange(1, p**(N - v))
    return p**v * u


def sample(p):
    """Column 0 and row 0 at random, often with two entries close; the rest by additivity."""
    col = [element(p) for _ in range(3)]
    row = [col[0]] + [element(p) for _ in range(2)]
    for arr, lo in ((col, 1), (row, 1)):
        if random.random() < 0.6:
            k = random.randrange(lo, 3)
            i = random.choice([t for t in range(3) if t != k])
            t = random.randint(1, 6)
            arr[k] = (arr[i] + p**t * random.randrange(1, p**(N - t))) % p**N
    if row[0] != col[0]:
        return None
    x = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            c = row[j] if i == 0 else col[i] if j == 0 else cbrt(col[i]**3 + row[j]**3 - col[0]**3, p)
            if c is None:
                return None
            x[i][j] = c
    return x


def det(x, p):
    return (x[0][0] * (x[1][1] * x[2][2] - x[1][2] * x[2][1])
            - x[0][1] * (x[1][0] * x[2][2] - x[1][2] * x[2][0])
            + x[0][2] * (x[1][0] * x[2][1] - x[1][1] * x[2][0])) % p**N


def perm_min(v):
    return min(sum(v[s[i]][i] for i in range(3)) for s in PERMS)


def credit(x, p):
    """nonunitCredit as defined in NonunitGapDeterminant.lean."""
    w = [[val(x[i][j], p) for j in range(3)] for i in range(3)]
    t = [list(r) for r in zip(*x)]

    def row_parts(y, wy):
        er = lambda i, k: val(y[k][0]**3 - y[i][0]**3, p)
        rd = lambda i, k, j: er(i, k) - 2 * min(wy[i][j], wy[k][j])
        return er, rd

    er, rd = row_parts(x, w)
    ec = lambda j, l: val(x[0][l]**3 - x[0][j]**3, p)
    cd = lambda j, l, i: ec(j, l) - 2 * min(w[i][j], w[i][l])
    ert, rdt = row_parts(t, [list(r) for r in zip(*w)])

    def mixed(i, k, j, l):
        if all(w[a][b] == 0 for a in (i, k) for b in (j, l)):
            return er(i, k) + ec(j, l)
        return max(min(rd(i, k, j), rd(i, k, l)), min(cd(j, l, i), cd(j, l, k)))

    best = 0
    for pi in PERMS:
        rows = perm_min([w[pi[0]], [rd(pi[0], pi[1], j) for j in range(3)],
                         [rd(pi[1], pi[2], j) for j in range(3)]])
        wt = [list(r) for r in zip(*w)]
        cols = perm_min([wt[pi[0]], [rdt(pi[0], pi[1], j) for j in range(3)],
                         [rdt(pi[1], pi[2], j) for j in range(3)]])
        best = max(best, rows, cols)
        for rho in PERMS:
            v = [[w[pi[0]][rho[0]], cd(rho[0], rho[1], pi[0]), cd(rho[1], rho[2], pi[0])],
                 [rd(pi[0], pi[1], rho[0]), mixed(pi[0], pi[1], rho[0], rho[1]),
                  mixed(pi[0], pi[1], rho[1], rho[2])],
                 [rd(pi[1], pi[2], rho[0]), mixed(pi[1], pi[2], rho[0], rho[1]),
                  mixed(pi[1], pi[2], rho[1], rho[2])]]
            best = max(best, perm_min(v))
    gaps = sum(er(*q) + ec(*q) for q in ((0, 1), (0, 2), (1, 2)))
    return best, gaps, w


def main(trials):
    random.seed(20261130)
    for p in (2, 5, 11):
        out = Counter()
        for _ in range(trials):
            x = sample(p)
            if x is None:
                continue
            for i, k in ((0, 1), (0, 2), (1, 2)):
                for j in range(3):
                    a, b = x[i][j], x[k][j]
                    assert val(b - a, p) + 2 * min(val(a, p), val(b, p)) == val(b**3 - a**3, p)
            c, gaps, w = credit(x, p)
            if min(map(min, w)) > 0 or max(map(max, w)) == 0:
                continue
            d = val(det(x, p), p)
            if d >= N - 5 or gaps >= N - 5:
                continue
            capped = min(c, gaps)
            assert capped <= d
            out['grids'] += 1
            out['credit = v(det)'] += c == d
            out['v(Delta)'] += gaps
            out['credited (capped)'] += capped
            out['credit >= 1 when p | Delta'] += gaps > 0 and capped >= 1
            out['p | Delta'] += gaps > 0
        print(p, dict(out))


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3000)
