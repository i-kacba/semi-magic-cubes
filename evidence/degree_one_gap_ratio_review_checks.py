"""Exact checks of the kernel reconstruction in degree_one_gap_ratio.md.

    python3 -I degree_one_gap_ratio_review_checks.py [bound]

On Q = C/Z[zeta], for every n = 1 mod (1-zeta), not a unit, with N(n) <= bound:
the kernels ker(n - zeta^j) have size N(n - zeta^j) and meet pairwise in
S = ker(1 - zeta), B_n has 3N(n) - 6 points, B_{zeta n} = B_n, and
B_n = B_m forces m in zeta^k {n, conj(n)}. Points r + s*zeta are kept as
exact pairs of fractions modulo 1.
"""
from fractions import Fraction
from itertools import product
import sys

UNITS = [(1, 0), (0, 1), (-1, -1)]  # 1, zeta, zeta^2 in the basis (1, zeta)
failures = 0


def ok(name, cond):
    global failures
    failures += not cond
    print(('ok   ' if cond else 'FAIL ') + name)


def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def norm(a):
    return a[0] * a[0] - a[0] * a[1] + a[1] * a[1]


def conj(a):
    return (a[0] - a[1], -a[1])


def kernel(a):
    """ker(a) = conj(a)/N(a) * Z[zeta] modulo Z[zeta]."""
    n, c = norm(a), conj(a)
    pts = set()
    for r, s in product(range(n), repeat=2):
        x0, x1 = mul(c, (r, s))
        pts.add((Fraction(x0, n) % 1, Fraction(x1, n) % 1))
    return frozenset(pts)


bound = int(sys.argv[1]) if len(sys.argv) > 1 else 100
S = kernel(sub(UNITS[0], UNITS[1]))
r = int(bound ** 0.5) + 2
ns = [(a, b) for a in range(-r, r + 1) for b in range(-r, r + 1)
      if 3 <= norm((a, b)) <= bound and (a + b) % 3 == 1]

sizes = intersections = True
B = {}
for n in ns:
    ks = [kernel(sub(n, u)) for u in UNITS]
    sizes &= all(len(k) == norm(sub(n, u)) for k, u in zip(ks, UNITS))
    intersections &= all(ks[i] & ks[j] == S for i in range(3) for j in range(i + 1, 3))
    B[n] = frozenset().union(*ks) - S

ok(f'|ker(n - zeta^j)| = N(n - zeta^j) for {len(ns)} values of n', sizes)
ok('kernels for n meet pairwise in S', intersections)
ok('|B_n| = 3N(n) - 6', all(len(B[n]) == 3 * norm(n) - 6 for n in ns))

forward = zeta_orbit = True
shared_conjugates = set()
for n, m in product(ns, repeat=2):
    zorb = {mul(u, n) for u in UNITS}
    corb = {mul(u, conj(n)) for u in UNITS}
    same = B[n] == B[m]
    forward &= not same or m in zorb | corb
    zeta_orbit &= m not in zorb or same
    if same and m in corb - zorb:
        shared_conjugates.add(min(zorb))
ok(f'B_n = B_m implies m in zeta^k {{n, conj(n)}} ({len(ns) ** 2} pairs)', forward)
ok('B_(zeta n) = B_n', zeta_orbit)
print('conjugate pairs with equal B_n, up to zeta:', sorted(shared_conjugates))

print('all checks passed' if failures == 0 else f'{failures} checks FAILED')
sys.exit(failures != 0)
