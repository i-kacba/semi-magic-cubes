"""All primitive a,w > 0 with gcd(a,w) = 1, w <= W, b^3 = a^3 + 152551 w^3 and c^3 = a^3 + 8727992 w^3.

Every w <= W is covered, whatever its number of split primes. The first gap h = b - a divides
D = 152551 w^3 and h < 54w. For a prime l with l != 3 and l not dividing a, l divides at most one
of h and 3a^2+3ah+h^2, so v_l(h) is 0 or v_l(D). A prime l = 2 (mod 3) dividing w has
v_l(h) = 3 v_l(w), and 3 | w gives v_3(h) in {3v-1, 3v}. Every admissible h is enumerated and
a is recovered from 4(D/h) - h^2 = 3(2a+h)^2. With --brute N the script also checks w <= N
against all h < 54w.

Usage: python3 -B third_row_finite_two_search.py [W] [--brute N]
"""
import itertools
import math
import sys

W = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 254616
BRUTE = int(sys.argv[sys.argv.index("--brute") + 1]) if "--brute" in sys.argv else 0
SEVEN = {7: 1, 19: 1, 31: 1, 37: 1}  # 152551 = 7*19*31*37

spf = list(range(W + 1))
for i in range(2, math.isqrt(W) + 1):
    if spf[i] == i:
        for j in range(i * i, W + 1, i):
            if spf[j] == j:
                spf[j] = i


def factor(n):
    f = {}
    while n > 1:
        p = spf[n]
        f[p] = f.get(p, 0) + 1
        n //= p
    return f


def icbrt(n):
    x = round(n ** (1 / 3))
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x


def start(w, h):
    """The a > 0 with (a+h)^3 = a^3 + 152551 w^3, or None."""
    D = 152551 * w ** 3
    if D % h:
        return None
    t = 4 * (D // h) - h * h
    if t <= 0 or t % 3:
        return None
    s = math.isqrt(t // 3)
    if s * s != t // 3 or s <= h or (s - h) % 2:
        return None
    return (s - h) // 2


def gaps(w, f):
    opts = []
    for l in set(f) | set(SEVEN):
        v = 3 * f.get(l, 0) + SEVEN.get(l, 0)
        if l == 3:
            opts.append([v - 1, v])
        elif l % 3 == 2:
            opts.append([v])
        else:
            opts.append([0, v])
    primes = list(set(f) | set(SEVEN))
    for exps in itertools.product(*opts):
        h = math.prod(l ** e for l, e in zip(primes, exps))
        if h < 54 * w:
            yield h


first, full, tested = [], [], 0
for w in range(1, W + 1):
    f = factor(w)
    for h in gaps(w, f):
        tested += 1
        a = start(w, h)
        if a is None or math.gcd(a, w) != 1:
            continue
        first.append((w, a))
        c3 = a ** 3 + 8727992 * w ** 3
        if icbrt(c3) ** 3 == c3:
            full.append((w, a, a + h, icbrt(c3)))

print(f"W = {W}, first gaps tested = {tested}")
print(f"primitive solutions of the first equation: {len(first)}")
for w, a in sorted(first):
    split = sorted(p for p in factor(w) if p % 3 == 1)
    print(f"  w={w} a={a} split={split} factorization={factor(w)}")
print(f"solutions of both equations (w,a,b,c): {full}")

if BRUTE:
    brute = sorted((w, a) for w in range(1, BRUTE + 1) for h in range(1, 54 * w)
                   if (a := start(w, h)) is not None and math.gcd(a, w) == 1)
    mine = sorted(x for x in first if x[0] <= BRUTE)
    print(f"brute force over all h < 54w, w <= {BRUTE}: {len(brute)} solutions, agree = {brute == mine}")
