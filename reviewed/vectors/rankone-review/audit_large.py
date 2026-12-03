"""Exact modular sieve for every shifted word of largest index 7 through 34."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt
from pathlib import Path

from audit_words import enumerate_words, index


def add(p1, p2, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x, y = p1
    u, v = p2
    if x == u:
        if (y + v) % p == 0:
            return None
        a, b = 3*x*x, 2*y
    else:
        a, b = v-y, u-x
    slope = a*pow(b, -1, p) % p
    x3 = (slope*slope-x-u) % p
    return x3, (slope*(x-x3)-y) % p


def ordinates(q, family, p, bound):
    t = (q**3 if family == 2 else q*q-1) % p
    k = t*t*(t+1)**3 % p
    if k == 0:
        return None
    base = t*(t+1) % p, t*(t+1)**2 % p
    torsion = (-(q*q)*(t+1) % p, 0) if family == 2 else (0, t*q**3 % p)
    offsets = [None]
    for _ in range(1, family):
        offsets.append(add(offsets[-1], torsion, p))
    assert add(offsets[-1], torsion, p) is None
    multiple = None
    values = {}
    for n in range(1, bound+1):
        multiple = add(multiple, base, p)
        opposite = None if multiple is None else (multiple[0], -multiple[1] % p)
        for j, off in enumerate(offsets):
            for signed_n, point in ((n, multiple), (-n, opposite)):
                mark = add(point, off, p)
                values[signed_n, j] = None if mark is None else mark[1]
    return k, values


def allowed(q, family, p, bound, cases, all_cases):
    data = ordinates(q, family, p, bound)
    if data is None:
        return all_cases
    k, y = data
    bits = bytearray((len(cases)+7)//8)
    for i, marks in enumerate(cases):
        a, b, c = (y[m] for m in marks)
        if a is None or b is None or c is None or (a*b+a*c+b*c+k) % p == 0:
            bits[i//8] |= 1 << (i % 8)
    return int.from_bytes(bits, "little")


def sieve(family, height, words):
    bound = max(map(index, words))
    cases = [tuple(zip(w, o)) for w in words for o in product(range(family), repeat=3)
             if any(o)]
    all_cases = (1 << len(cases)) - 1
    params = [Fraction(u, v) for u in range(-height, height+1)
              for v in range(1, height+1) if gcd(u, v) == 1]
    excluded = {Fraction(-1), Fraction(0), Fraction(2)} if family == 2 else {
        Fraction(-3), Fraction(-1), Fraction(0), Fraction(1), Fraction(3)}
    candidates = {q: all_cases for q in params if q not in excluded}
    print(f"Order {family}, H <= {height}, {len(params)} parameters, "
          f"{len(candidates)} after degenerate/torsion exclusion, {len(cases)} cases each")
    for p in (17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
              79, 83, 89, 97, 101, 103, 107, 109, 113):
        assert all(p % j for j in range(2, 1 + isqrt(p)))
        cache = {}
        for q, bits in list(candidates.items()):
            if q.denominator % p == 0:
                continue
            residue = q.numerator * pow(q.denominator, -1, p) % p
            if residue not in cache:
                cache[residue] = allowed(residue, family, p, bound, cases, all_cases)
            remains = bits & cache[residue]
            if remains:
                candidates[q] = remains
            else:
                del candidates[q]
        print(f"  p={p}: {len(candidates)} parameters, "
              f"{sum(x.bit_count() for x in candidates.values())} cases retained")
        if not candidates:
            break
    for q, bits in candidates.items():
        while bits:
            lowest = bits & -bits
            w, o = zip(*cases[lowest.bit_length()-1])
            yield [family, q, list(w), list(o)]
            bits ^= lowest


if __name__ == "__main__":
    words = [w for w in enumerate_words() if index(w) >= 7]
    survivors = list(sieve(2, 8, words)) + list(sieve(3, 38, words))
    print("Survivors for exact rational verification", len(survivors))
    def row_text(row):
        f, q, w, o = row
        return f"[{f},{q},{w},{o}]"
    Path("large_survivors.gpinput").write_text(
        "[" + ",".join(map(row_text, survivors)) + "]\n"
    )
