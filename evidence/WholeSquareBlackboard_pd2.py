"""PD2 falsifier probe: inert primitive divisors of the O-depth sequence on rank-one
row cubics.  For n = 2..NMAX, D_n = |y - x| of nG (primitive coordinates).  At a good
inert prime l (l = 2 mod 3, l not dividing 3pq(q-p)) one has v_l(D_n) > 0 iff
ord(G mod l) | n, so the inert primitive part of D_n is what PD2 needs.

Status per (curve, n): 'ok' = an inert primitive prime with exponent not 0 mod 3 found;
'FAIL' = complete factorisation shows none; '?' = composite cofactor left unfactored.
"""
import math
import sys

import cypari2

from WholeSquareBlackboard_rankone import cube_free, rank_of, small_points, approx_height
from WholeSquareBlackboard_rowcubic import Group

pari = cypari2.Pari()


def factor_bounded(n, lim=10**6):
    """Return (dict prime->exp, unfactored cofactor) using trial division + quick checks."""
    fac = pari.factor(n, lim)
    primes, exps = [list(v) for v in fac]
    out, rest = {}, 1
    for pr, e in zip(primes, exps):
        pr, e = int(pr), int(e)
        if pr < lim or pari.ispseudoprime(pr):
            out[pr] = out.get(pr, 0) + e
        else:
            rest *= pr**e
    if rest > 1 and len(str(rest)) <= 60:
        for pr, e in zip(*[list(v) for v in pari.factor(rest)]):
            out[int(pr)] = out.get(int(pr), 0) + int(e)
        rest = 1
    return out, rest


def run(qmax, nmax, limit_curves):
    seen = 0
    summary = {"ok": 0, "FAIL": 0, "?": 0}
    fails = []
    for q in range(3, qmax + 1):
        for p in range(1, q):
            if math.gcd(p, q) != 1 or q == 2 * p or p > q - p:
                continue  # (p, q) and (q-p, q) give the same N; keep one
            N = cube_free(p * q * (q - p))
            if N in (1, 2):
                continue
            lo, hi = rank_of(N)
            if not (lo == hi == 1):
                continue
            G = Group(p, q)
            pts = small_points(G, p, q, 60)
            if not pts:
                continue
            gen = min(pts, key=lambda P: approx_height(G, P))
            bad = 3 * p * q * (q - p)
            seen_primes = set()
            cur = gen
            row = []
            for n in range(1, nmax + 1):
                if n > 1:
                    cur = G.add(cur, gen)
                x, y, z = cur
                D = abs(y - x)
                fac, rest = factor_bounded(D)
                new = {pr: e for pr, e in fac.items() if pr not in seen_primes}
                seen_primes.update(fac)
                if n == 1:
                    continue
                inert = [pr for pr, e in new.items()
                         if pr % 3 == 2 and bad % pr and e % 3]
                if inert:
                    st = "ok"
                elif rest > 1:
                    st = "?"
                else:
                    st = "FAIL"
                    fails.append((p, q, N, n, D if len(str(D)) < 40 else f"{len(str(D))} digits"))
                summary[st] += 1
                row.append(st)
            print(f"p={p} q={q} N={N} G={gen}: " + " ".join(f"{n}:{s}" for n, s in zip(range(2, nmax + 1), row)), flush=True)
            seen += 1
            if seen >= limit_curves:
                print("summary", summary)
                print("fails", fails)
                return
    print("summary", summary)
    print("fails", fails)


if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
