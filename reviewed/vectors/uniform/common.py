"""Shared helpers for the vectors/uniform scripts.  Python 3 standard library only.

Loads the eight-cube control grids through the existing read-only loader
(foundations/check.py) and provides exact integer / p-adic utilities.
"""
from fractions import Fraction as Fr
from itertools import permutations, product
from math import gcd, isqrt, prod
from pathlib import Path
import runpy
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
VEC = HERE.parent
_F = runpy.run_path(str(VEC / 'foundations' / 'check.py'))
SEEDS = Path(__file__).resolve().parents[3] / "evidence/seeds-20000.txt"
I3 = range(3)
PERMS = list(permutations(I3))


def icbrt(n):
    """Integer cube root of a (possibly negative) integer, or None."""
    if n < 0:
        r = icbrt(-n)
        return None if r is None else -r
    r = round(n ** (1 / 3)) if n < 10 ** 45 else int(_iroot3(n))
    for c in (r - 1, r, r + 1):
        if c ** 3 == n:
            return c
    r = _iroot3(n)
    return r if r ** 3 == n else None


def _iroot3(n):
    lo, hi = 0, 1
    while hi ** 3 <= n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def controls(limit=400):
    """Yield (P, Q) with cells M[i][j] = P[i] - Q[j]; exactly eight cells are cubes."""
    for P, R in _F['grids'](SEEDS, limit):
        yield tuple(P), tuple(R)


def cells(P, Q):
    return [[P[i] - Q[j] for j in I3] for i in I3]


def invariants(P, Q):
    e1 = lambda t: sum(t)
    e2 = lambda t: t[0] * t[1] + t[0] * t[2] + t[1] * t[2]
    e3 = lambda t: t[0] * t[1] * t[2]
    S = e1(P) - e1(Q)
    E2 = e2(P) - e2(Q)
    E3 = e3(P) - e3(Q)
    return S, E2, E3, E2 * E2 - 4 * S * E3


def vp(n, p):
    if n == 0:
        return 10 ** 9
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def small_factor(n, bound=10 ** 6):
    """Trial-division part of |n|: dict of prime -> exponent, and the cofactor."""
    n = abs(n)
    out = {}
    p = 2
    while p <= bound and p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out[p] = e
        p += 1 if p == 2 else 2
    if 1 < n <= bound * bound:
        out[n] = out.get(n, 0) + 1
        n = 1
    return out, n


def sqrt_mod_pk(a, p, k):
    """A square root of a modulo p**k for odd p not dividing a, or None."""
    a %= p ** k
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    # Tonelli-Shanks modulo p
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
    else:
        q, s = p - 1, 0
        while q % 2 == 0:
            q //= 2
            s += 1
        z = 2
        while pow(z, (p - 1) // 2, p) != p - 1:
            z += 1
        m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
        while t != 1:
            i, t2 = 0, t
            while t2 != 1:
                t2 = t2 * t2 % p
                i += 1
            b = pow(c, 1 << (m - i - 1), p)
            m, c = i, b * b % p
            t, r = t * c % p, r * b % p
    mod = p
    for _ in range(k.bit_length() + 1):
        mod = min(mod * mod, p ** k)
        r = (r - (r * r - a) * pow(2 * r, -1, mod)) % mod
        if mod == p ** k:
            break
    assert (r * r - a) % p ** k == 0
    return r
