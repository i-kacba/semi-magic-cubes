"""Same-scale collisions on rank-one row cubics (whole-square blackboard).

For coprime 0 < p < q with q != 2p, the row cubic C: q*y^3 = p*z^3 + (q-p)*x^3
carries O = (1:1:1).  A positive point (x:y:z) is a row of positive cubes whose
gaps are p*w^3, q*w^3 with w^3 = (y^3-x^3)/p (after scaling x to 1), i.e. its
scale is f(P) = (y^3-x^3)/(p*x^3) in Q*/Q*^3.  Two rows share both gaps after a
positive rescaling iff f(P)/f(Q) is a positive rational cube.

Usage: python -B WholeSquareBlackboard_rankone.py QMAX M SEARCH
  QMAX   largest q in the ratio scan
  M      indices -M..M of the multiples nG
  SEARCH brute-force box for small points on C
"""
import math
import sys
from fractions import Fraction as Fr

import cypari2

from WholeSquareBlackboard_rowcubic import Group, norm

pari = cypari2.Pari()
pari.allocatemem(4 * 10**8, silent=True) if hasattr(pari, "allocatemem") else None


def cube_free(n):
    out = 1
    for pr, e in zip(*[list(v) for v in pari.factor(n)]):
        out *= int(pr) ** (int(e) % 3)
    return out


def is_cube(n):
    if n == 0:
        return True
    s = -1 if n < 0 else 1
    r = round(abs(n) ** (1 / 3)) if abs(n) < 10**300 else None
    if r is not None:
        for c in (r - 1, r, r + 1):
            if c >= 0 and c**3 == abs(n):
                return True
        return False
    return bool(pari.ispower(abs(n), 3))


def rank_of(N):
    E = pari.ellinit([0, 0, 0, 0, -432 * N * N])
    r = pari.ellrank(E)
    return int(r[0]), int(r[1])


def small_points(G, p, q, box):
    pts = set()
    for x in range(-box, box + 1):
        for z in range(-box, box + 1):
            if x == 0 and z == 0:
                continue
            if math.gcd(x, z) != 1:
                continue
            num = p * z**3 + (q - p) * x**3
            if num % q:
                continue
            v = num // q
            if not is_cube(v):
                continue
            r = round(abs(v) ** (1 / 3))
            for c in (r - 1, r, r + 1):
                if c**3 == abs(v):
                    y = c if v >= 0 else -c
                    pts.add(norm((x, y, z)))
    pts.discard((1, 1, 1))
    return sorted(pts)


def naive_h(P):
    return math.log(max(abs(c) for c in P))


def approx_height(G, P, k=4):
    Q = P
    for _ in range(k):
        Q = G.add(Q, Q)
    return naive_h(Q) / 4**k


def multiples(G, P, M):
    out = {1: P}
    cur = P
    for n in range(2, M + 1):
        cur = G.add(cur, P)
        out[n] = cur
    negP = G.neg(P)
    out[-1] = negP
    cur = negP
    for n in range(2, M + 1):
        cur = G.add(cur, negP)
        out[-n] = cur
    return out


def f_value(p, P):
    x, y, z = P
    return Fr(y**3 - x**3, p * x**3)


def positive(P):
    return all(c > 0 for c in P) or all(c < 0 for c in P)


SMALL = [pr for pr in range(2, 200) if all(pr % d for d in range(2, int(pr**0.5) + 1))]


def signature(fv):
    num, den = fv.numerator, fv.denominator
    sig = [1 if fv > 0 else -1]
    for pr in SMALL:
        e = 0
        while num % pr == 0:
            num //= pr
            e += 1
        while den % pr == 0:
            den //= pr
            e -= 1
        sig.append(e % 3)
    return tuple(sig)


def same_scale(f1, f2):
    r = f1 / f2
    return r > 0 and is_cube(r.numerator) and is_cube(r.denominator)


def run(qmax, M, box):
    for q in range(3, qmax + 1):
        for p in range(1, q):
            if math.gcd(p, q) != 1 or q == 2 * p:
                continue
            N = cube_free(p * q * (q - p))
            if N in (1, 2):
                continue
            lo, hi = rank_of(N)
            if not (lo == hi == 1):
                continue
            G = Group(p, q)
            pts = small_points(G, p, q, box)
            if not pts:
                print(f"p={p} q={q} N={N} rank1: no small point in box {box}")
                continue
            hts = sorted((approx_height(G, P), P) for P in pts)
            gen = hts[0][1]
            mult = multiples(G, gen, M)
            pos = {n: P for n, P in mult.items() if positive(P)}
            fv = {n: f_value(p, P) for n, P in pos.items()}
            sig = {n: signature(v) for n, v in fv.items()}
            pairs = []
            ns = sorted(pos)
            for i, a in enumerate(ns):
                for b in ns[i + 1:]:
                    if sig[a] == sig[b] and same_scale(fv[a], fv[b]):
                        pairs.append((a, b))
            print(f"p={p} q={q} N={N} gen={gen} hhat~{hts[0][0]:.3f} "
                  f"positive indices={len(pos)} same-scale pairs={pairs}", flush=True)


if __name__ == "__main__":
    qmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    box = int(sys.argv[3]) if len(sys.argv) > 3 else 60
    run(qmax, M, box)
