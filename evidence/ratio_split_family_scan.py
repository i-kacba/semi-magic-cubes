"""Computational survey behind RatioSplitFamily.lean (external evidence, not a proof).

For m = 3, n = k^3 (3 not dividing k) the quotient is E(3, k^3) and kappa = 8 k^3 (9 - k^6).

  inert      the k <= K with no prime = 1 (mod 3) dividing k(9 - k^6) (the complete list; Lean
             certifies each listed member, not the completeness);
  split      the k <= K with exactly one split prime q | k(9 - k^6), with the outcome of the
             mod-9 test Test9 for pi = x + y*zeta, N(pi) = q;
  rank       PARI ellrank for the split k that pass the test (optional bound).

    python3 ratio_split_family_scan.py inert 400
    python3 ratio_split_family_scan.py split 400
    /tmp/rqr-venv/bin/python -IB ratio_split_family_scan.py rank 40
"""

import sys


def factor(n):
    n, out, d = abs(n), {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def zmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def zconj(x):
    return (x[0] - x[1], -x[1])


def rep(p, a):
    return [(1, 0), p, zmul(p, p), zconj(p), zmul(zconj(p), zconj(p))][a]


ZPOW = [(1, 0), (0, 1), (-1, -1)]


def test9(p):
    """Mirror of RatioSplitFamily.Test9: True when the test passes."""
    for i in range(3):
        for a in range(5):
            e = zmul(ZPOW[i], rep(p, a))
            for A in range(9):
                for B in range(9):
                    g = (A, B)
                    q = zmul(e, zmul(g, zmul(g, g)))
                    q1, q2 = q[0] % 9, q[1] % 9
                    if (3 * q1) % 9 and (3 * (q2 - 2 * q1)) % 9 == 0:
                        return False
                    if (3 * q1) % 9 and q2 == 0 and (i, a) != (0, 0):
                        return False
    return True


def find_pi(q):
    for y in range(1, q):
        for x in range(0, 2 * y + 1):
            if x * x - x * y + y * y == q:
                return (x, y)
    return None


def split_rows(bound):
    rows = []
    for k in range(1, bound + 1):
        if k % 3 == 0:
            continue
        f = factor(k * (9 - k ** 6))
        split = [p for p in f if p % 3 == 1]
        if len(split) == 1:
            q = split[0]
            pi = find_pi(q)
            rows.append((k, q, pi, test9(pi)))
    return rows


def main():
    mode, bound = sys.argv[1], int(sys.argv[2])
    if mode == "inert":
        mem = [k for k in range(1, bound + 1) if k % 3 and
               all(p == 2 or p % 3 == 2 for p in factor(k * (9 - k ** 6)))]
        print(len(mem), mem)
    elif mode == "split":
        rows = split_rows(bound)
        print("single split prime:", len(rows))
        print("passing Test9:", [(k, q, pi) for k, q, pi, ok in rows if ok])
        print("failing Test9:", [(k, q) for k, q, pi, ok in rows if not ok])
    elif mode == "rank":
        from cypari2 import Pari
        gp = Pari()
        gp.allocatemem(8 * 10**8)
        for k, q, pi, ok in split_rows(bound):
            n = k ** 3
            a, b = 3 * n, 36 * n
            rk = gp(f"ellrank(ellinit([0,{a * a},0,{2 * a * b},{b * b}]))")[:2]
            print(k, q, pi, "Test9" if ok else "fails", "rank", list(rk), flush=True)


if __name__ == "__main__":
    main()
