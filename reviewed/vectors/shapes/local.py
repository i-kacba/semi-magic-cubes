"""Exact residue constraints for two or three zero marks on a line."""
from collections import defaultdict
from itertools import product, permutations, combinations
from math import prod

I = range(3)
CELLS = tuple(product(I, repeat=2))
PERMS = tuple(permutations(I))


def data(m):
    s = sum(m[i, 0] for i in I) + sum(m[0, j] - m[0, 0] for j in I)
    u3, ell = {}, {}
    for i, j in CELLS:
        row = prod(m[i, k] for k in I if k != j)
        column = prod(m[k, j] for k in I if k != i)
        u3[i, j] = row*column
        ell[i, j] = row+column-s*m[i, j]
    d = ell[0, 0]**2-4*u3[0, 0]
    return s, d, u3, ell


def possible(m, mod):
    s, d, u3, ell = data(m)
    # At split primes changing a cube-root phase simply rescales the trace.
    # Modulo 9 only the cube root modulo 3 enters the linear term.
    root = {r**3 % mod: r for r in range(mod)}
    z_flags = {k: any((t**3 - 3*root[u3[k] % mod]*t - ell[k]) % mod == 0
                      for t in range(mod)) for k in CELLS}
    r_flags = []
    if mod == 9:
        for pi in PERMS:
            a, b, c = (m[i, pi[j]]*m[j, pi[i]] for i, j in combinations(I, 2))
            h = (a+b+c)**2-(a*b+b*c+c*a)
            n = (a+b+c)*h-a*b*c
            r_flags.append(n % 3 == 0)
    line_max = max(*(sum(z_flags[i, j] for j in I) for i in I),
                   *(sum(z_flags[i, j] for i in I) for j in I))
    return s % mod, d % mod, line_max, frozenset(z_flags.values()), frozenset(r_flags)


def split_shape(m, p):
    _, d, _, ell = data(m)
    delta = next((a for a in range(1, p) if (a*a-d) % p == 0), None)
    if delta is None:
        return None
    omega = next(a for a in range(2, p) if a**3 % p == 1)
    roots = {pow(omega, i, p): i for i in I}
    half = pow(2, -1, p)
    chars = {}
    for cell in CELLS:
        value = (ell[cell]+delta)*half % p
        if value:
            chars[cell] = roots[pow(value, (p-1)//3, p)]
        else:
            other = (ell[cell]-delta)*half % p
            chars[cell] = -roots[pow(other, (p-1)//3, p)] % 3
    if not any(chars.values()):
        return 'all zero'
    for c in (chars, {(j, i): a for (i, j), a in chars.items()}):
        if set(c[i, 0] for i in I) == set(I) and all(c[i, j] == c[i, 0] for i, j in CELLS):
            return 'three constant lines'
    return 'incompatible with dimension one'


def allowed(mod):
    cubes = {r**3 % mod for r in range(mod)}
    p = 3 if mod == 9 else mod
    patterns = defaultdict(set)
    for row in product(sorted(cubes), repeat=3):
        offsets = [x for x in range(mod) if all((x+a) % mod in cubes for a in row)]
        for x, y in product(offsets, repeat=2):
            m = {(i, j): (a+row[j]) % mod for i, a in enumerate((0, x, y)) for j in I}
            if not any(v % p for v in m.values()):
                continue
            s, d, line_max, z_flags, r_flags = possible(m, mod)
            shape = (split_shape(m, mod) or '') if mod != 9 else ''
            patterns[d].add((line_max, tuple(sorted(z_flags)), tuple(sorted(r_flags)), shape))
            if mod == 9:
                expected = {0: (True, True), 1: (True, False),
                            5: (False, True), 6: (False, False)}
                z, r = expected[d]
                assert z_flags == {z} and r_flags == {r}, (s, d, m)
    return patterns


if __name__ == '__main__':
    for mod in (9, 7, 13):
        for d, patterns in sorted(allowed(mod).items()):
            print(mod, d, sorted(patterns))
