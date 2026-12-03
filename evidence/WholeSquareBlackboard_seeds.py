"""Adversarial control for the rank-one route: are the two same-scale starts of the
saved seed pairs ever dependent on their row cubic?

For every line "H K" of seeds-20000.txt, recompute both positive integral starts a
(a^3+H and a^3+K cubes), map them to the row cubic q*y^3 = p*z^3 + (q-p)*x^3 with
(p,q) = (H,K)/gcd, and estimate the Neron-Tate regulator of the two points by
repeated doubling.  A (near) zero regulator flags a dependent pair, which is then
confirmed or refuted exactly with the group law.

Usage: python -B WholeSquareBlackboard_seeds.py [LIMIT]
"""
import math
import sys

import cypari2

from WholeSquareBlackboard_rowcubic import Group, norm

pari = cypari2.Pari()


def icbrt(n):
    r = int(round(n ** (1 / 3)))
    while r**3 > n:
        r -= 1
    while (r + 1) ** 3 <= n:
        r += 1
    return r


def starts(H, K):
    out = []
    for d in pari.divisors(H):
        d = int(d)
        if d**3 >= H:
            break
        disc = 12 * d * H - 3 * d**4
        if disc < 0:
            continue
        s = math.isqrt(disc)
        if s * s != disc:
            continue
        num = s - 3 * d * d
        if num <= 0 or num % (6 * d):
            continue
        a = num // (6 * d)
        b = a + d
        assert b**3 - a**3 == H
        c = icbrt(a**3 + K)
        if c**3 == a**3 + K:
            out.append((a, b, c))
    return out


def hhat(G, P, k=4):
    Q = P
    for _ in range(k):
        Q = G.add(Q, Q)
    return math.log(max(abs(c) for c in Q)) / 4**k


def mul(G, n, P):
    if n < 0:
        return mul(G, -n, G.neg(P))
    R = None
    B = P
    while n:
        if n & 1:
            R = B if R is None else G.add(R, B)
        B = G.add(B, B)
        n >>= 1
    return R


def main(limit):
    rows = [tuple(map(int, l.split())) for l in open("seeds-20000.txt") if l.strip()]
    rows = rows[:limit]
    flagged = []
    stats = []
    for idx, (H, K) in enumerate(rows):
        st = starts(H, K)
        if len(st) != 2:
            print("unexpected start count", H, K, st)
            continue
        g = math.gcd(H, K)
        p, q = H // g, K // g
        G = Group(p, q)
        A, B = (norm(s) for s in st)
        assert G.F(A) == 0 and G.F(B) == 0
        hA, hB = hhat(G, A), hhat(G, B)
        hAB = hhat(G, G.add(A, B))
        pair = (hAB - hA - hB) / 2
        reg = hA * hB - pair * pair
        rel = reg / (hA * hB)
        stats.append(rel)
        if rel < 0.05:
            # exact search for m*A = +-n*B with small m, n
            hit = None
            for m in range(1, 13):
                for n in range(1, 13):
                    if abs(m * m * hA - n * n * hB) > 0.2 * max(hA, hB) * max(m, n) ** 2:
                        continue
                    if mul(G, m, A) == mul(G, n, B):
                        hit = (m, n)
                    elif mul(G, m, A) == mul(G, -n, B):
                        hit = (m, -n)
                    if hit:
                        break
                if hit:
                    break
            flagged.append((H, K, st, round(hA, 3), round(hB, 3), round(rel, 5), hit))
            print("FLAG", flagged[-1], flush=True)
        if idx % 500 == 0:
            print("progress", idx, flush=True)
    stats.sort()
    print("pairs tested:", len(stats))
    print("smallest relative regulators:", [round(s, 4) for s in stats[:10]])
    print("flagged:", len(flagged))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 10**9)
