"""Check the phase-pigeonhole lemma of simultaneous_arithmetic.md.

For three positive pairs (x_i, y_i) with one common cube gap H, put
d_i = y_i - x_i and, for i < k, e0 = x_k - x_i, e1 = y_k - y_i,
M_ik = x_i*y_k - x_k*y_i and Q_ik = e0^2 + e0*e1 + e1^2.
The lemma says that every prime power p^e || H with p != 3 and
p not dividing x_0*x_1*x_2 divides one of d_0, d_1, d_2, Q_01, Q_02, Q_12,
and that p | M_ik exactly when rows i and k have the same cube-root-of-unity
phase y/x mod p^e, in which case p^e | M_ik.

Data: every gap up to 10^12 with three positive pairs (the same enumeration as
minimum_gap.py), the source example, the 28-digit elliptic seed and the d=7
example of single_gap_limits.md. No search for grids is performed.
"""

import random
import sys
from itertools import combinations
from math import gcd, lcm

from complete import cube_pairs, cube_root_floor
from elliptic import SOURCE_PAIRS, three_pair_seed

LIMIT = 10**12 if len(sys.argv) < 2 else int(sys.argv[1])


def is_probable_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard(n):
    if n % 2 == 0:
        return 2
    while True:
        c = random.randrange(1, n)
        f = lambda v: (v * v + c) % n
        x = y = random.randrange(2, n)
        g = 1
        while g == 1:
            x, y = f(x), f(f(y))
            g = gcd(abs(x - y), n)
        if g != n:
            return g


def factor(n, out=None):
    out = {} if out is None else out
    if n == 1:
        return out
    if is_probable_prime(n):
        out[n] = out.get(n, 0) + 1
        return out
    for p in range(2, 1000):
        if n % p == 0:
            while n % p == 0:
                out[p] = out.get(p, 0) + 1
                n //= p
            return factor(n, out)
    g = pollard(n)
    factor(g, out)
    factor(n // g, out)
    return out


def strip(h, n):
    """Remove from h every prime dividing n."""
    while (g := gcd(h, n)) > 1:
        h //= g
    return h


def data(rows):
    rows = sorted(rows)
    d = [y - x for x, y in rows]
    pair = {}
    for i, k in combinations(range(3), 2):
        (xi, yi), (xk, yk) = rows[i], rows[k]
        e0, e1 = xk - xi, yk - yi
        pair[i, k] = dict(M=xi * yk - xk * yi, Q=e0 * e0 + e0 * e1 + e1 * e1,
                          m=e0 - e1, e0=e0)
    return rows, d, pair


def check_without_factoring(gap, rows):
    rows, d, pair = data(rows)
    assert all(y**3 - x**3 == gap for x, y in rows)
    good = strip(gap, 3 * rows[0][0] * rows[1][0] * rows[2][0])
    lq = lcm(*d, *(v["Q"] for v in pair.values()))
    lm = lcm(*d, *(v["M"] for v in pair.values()))
    assert lq % good == 0 and lm % good == 0, (gap, rows)
    needs_minor = lcm(*d) % good != 0
    return good, needs_minor


def check_with_factoring(gap, rows, stats):
    rows, d, pair = data(rows)
    xs = [x for x, _ in rows]
    # Spread bound: d[0] is the largest row increment, xs[2]-xs[0] the column spread.
    spread = max(d[0], 3 * (xs[2] - xs[0]) ** 2)
    for p, e in factor(gap).items():
        if p != 3:
            assert p < spread
            if any(x % p == 0 for x in xs):
                assert any(di % p == 0 for di in d)
            else:
                assert p**e <= d[0] or p**e < 3 * (xs[2] - xs[0]) ** 2
        if p == 3 or any(x % p == 0 for x in xs):
            continue
        q = p**e
        stats["prime powers"] += 1
        omega = [y * pow(x, -1, q) % q for x, y in rows]
        assert all(pow(w, 3, q) == 1 for w in omega)
        if p % 3 == 2:
            assert omega == [1, 1, 1]
            stats["inert"] += 1
        sinks = [di for di, w in zip(d, omega) if w == 1]
        for (i, k), v in pair.items():
            shared = omega[i] == omega[k]
            assert (v["M"] % p == 0) == shared and (v["M"] % q == 0) == shared
            if shared:
                if omega[i] == 1:
                    assert v["m"] % q == 0
                else:
                    assert v["Q"] % q == 0
                    sinks.append(v["Q"])
        assert sinks and any(s % q == 0 for s in sinks)
        if q**3 > gap:
            stats["above cube root"] += 1
            assert q < 3 * v_max(pair) ** 2
            assert all(w != 1 for w in omega) and len(set(omega)) < 3
        if len(set(omega)) == 3:
            stats["three distinct phases"] += 1
    inert = 1
    for p, e in factor(gap).items():
        if p % 3 == 2 and all(x % p for x in xs):
            inert *= p**e
    assert 2 * inert <= pair[0, 2]["m"]


def v_max(pair):
    return pair[0, 2]["e0"]


def main():
    from minimum_gap import gaps_with_three_pairs

    random.seed(1)
    stats = dict.fromkeys(("triples", "prime powers", "inert", "above cube root",
                           "three distinct phases", "minor needed"), 0)
    examples = {"source": [tuple(r) for r in SOURCE_PAIRS],
                "elliptic seed": three_pair_seed(),
                "d=7": [(6954, 13908), (3111, 13359), (47728, 48070)]}
    for name, rows in examples.items():
        gap = rows[0][1]**3 - rows[0][0]**3
        good, needed = check_without_factoring(gap, rows)
        print(f"{name}: gap has {len(str(gap))} digits, good part {good}, "
              f"minors needed {needed}")
    rows, d, pair = data(examples["source"])
    print(f"source: d={d}, M={[v['M'] for v in pair.values()]}, "
          f"Q={[v['Q'] for v in pair.values()]}, factor(gap)={factor(1147627)}")
    check_with_factoring(1147627, examples["source"], stats)

    count, gaps = gaps_with_three_pairs(LIMIT)
    print(f"gap limit {LIMIT}: {len(gaps)} gaps with three positive pairs", flush=True)
    for gap in map(int, gaps):
        pairs = sorted((cube_root_floor(a), cube_root_floor(b)) for a, b in cube_pairs(gap))
        assert all(y**3 - x**3 == gap for x, y in pairs)
        for rows in combinations(pairs, 3):
            stats["triples"] += 1
            _, needed = check_without_factoring(gap, rows)
            stats["minor needed"] += needed
            check_with_factoring(gap, rows, stats)
    print(stats)
    print("all assertions passed")


if __name__ == "__main__":
    main()
