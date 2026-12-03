"""Global points on the 44 diagonal cubics A X^3 + B Y^3 = C Z^3 (needs cypari2).

E: y^2 = x^3 + 16 k^2, k = ABC. A point (X:Y:Z) maps to x = -4AB XY/Z^2, y = 4k(2A X^3/(C Z^3) - 1),
so (y + 4k)/(8k) = A X^3/(C Z^3). The function y + 4k has divisor 3(T) - 3(O), T = (0, -4k), and
gives the Kummer map E(Q) -> Q*/Q*^3 with value 8k on T. Conversely, if y + 4k = 8k (A/C) s^3,
then X/Z = s and Y/Z = -x/(4AB s). So the cubic has a rational point iff A^2 B lies in the image.
Ranks: PARI ellrank (lower = upper bound), generators saturated at 3 by ellsaturation."""
import sys
from fractions import Fraction as Fr
import cypari2
from exclusive_diagonal_sieve import S44, factor

pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)


def vec(q, S):
    q = Fr(q)
    out, num, den = [], abs(q.numerator), q.denominator
    for p in S:
        e = 0
        while num % p == 0:
            num //= p; e += 1
        while den % p == 0:
            den //= p; e -= 1
        out.append(e % 3)
    for n in (num, den):
        r = int(pari.sqrtnint(n, 3))
        assert r ** 3 == n, ("support outside S", q)
    return out


def rank3(rows):
    rows, rk = [list(r) for r in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % 3), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = 1 if rows[rk][c] == 1 else 2
        rows[rk] = [x * inv % 3 for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(x - f * y) % 3 for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


for A, B, C in S44:
    k = A * B * C
    S = sorted(factor(6 * k))
    E = pari.ellinit([0, 0, 0, 0, 16 * k * k])
    lo, hi, _, pts = pari.ellrank(E)
    assert int(lo) == int(hi), (A, B, C)
    G = list(pari.ellsaturation(E, pts, 3)) if int(lo) else []
    gens = [vec(Fr(str(P[1])) + 4 * k, S) for P in G] + [vec(Fr(1, 8 * k), S)]
    has_point = rank3(gens + [vec(A * A * B, S)]) == rank3(gens)
    if int(lo) > 0:
        print((A, B, C), "rank", int(lo), "infinitely many points" if has_point else "NO rational point", flush=True)
        continue
    tors = pari.elltors(E)
    found = []
    for P in pari.elltors(E)[2] and [pari.ellmul(E, g, n) for g in tors[2] for n in range(int(tors[1][0]))] or []:
        if len(P) < 2 or P[0] == 0:
            continue                       # O, T, -T: degenerate points
        x, y = Fr(str(P[0])), Fr(str(P[1]))
        r = (y + 4 * k) * C / (8 * k * A)  # (X/Z)^3
        sx = int(pari.sqrtnint(abs(r.numerator), 3)); sy = int(pari.sqrtnint(r.denominator, 3))
        if sx ** 3 == abs(r.numerator) and sy ** 3 == r.denominator:
            s_ = Fr(sx if r > 0 else -sx, sy)
            found.append((s_, -x / (4 * A * B * s_)))
    print((A, B, C), "rank 0, torsion", int(tors[0]), "nondegenerate points X/Z, Y/Z:", found, flush=True)
