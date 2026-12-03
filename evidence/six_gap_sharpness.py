"""Local sharpness grids for 2^6 3^6 7^4 13^2 | gap product. Exact integer arithmetic.

Each grid is y[i][j] = A[i] + B[j]: positive, nine distinct values, every cell a p-adic
cube, and the product of the six axial value gaps has exact p-adic valuation 6, 6, 4, 2 at
p = 2, 3, 7, 13. A cell p^(3k) u (p not dividing u) is a p-adic cube when some a with p not
dividing a has a^3 = u mod p (p = 2, 7, 13) or mod 27 (p = 3), by Hensel's lemma.

The offsets start from the table in global_descent_determinant.md. Its grids have repeated
values at all four primes, zero cells at 2 and 3, and nonpositive cells at 2, 3 and 13; their
nonzero cells are already local cubes. Perturbations by multiples of p-powers remove the zero
and repeated cells, and a shift by a multiple of a large p-power makes every cell positive.

Run: python3 -B six_gap_sharpness.py          (checks and prints the grids)
     python3 -B six_gap_sharpness.py --lean   (prints the data block of SixGapSharpness.lean)
"""
import sys

PAIRS = [(0, 1), (0, 2), (1, 2)]
TARGET = {2: 6, 3: 6, 7: 4, 13: 2}
TABLE = {2: ((0, 8, -1), (1, 9, 0)), 3: ((0, 27, 1), (-1, 26, 0)),
         7: ((0, 7, 14), (1, 8, 6)), 13: ((0, 13, 6), (-5, 8, -1))}
# Perturbations of TABLE found by a small random search over p-power multiples.
PERTURBED = {2: ((0, -56, 63), (1, 9, -8)), 3: ((-27, 27, 487), (242, 26, 0)),
             7: ((0, 7, -7), (-13, 8, 6)), 13: ((-13, 13, 6), (-5, 8, -1))}


def vp(n, p):
    assert n != 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def gap_product(y):
    """Column-0 gaps for row pairs 01, 02, 12 times row-0 gaps for column pairs."""
    d = 1
    for (i, k) in PAIRS:
        d *= (y[k][0] - y[i][0]) * (y[0][k] - y[0][i])
    return d


def certificate(y, p):
    """(k, u, a) with y = p^(3k) u and a^3 = u mod p (mod 27 at p = 3), p not dividing a."""
    v = vp(y, p)
    assert v % 3 == 0, (y, p)
    u = y // p ** v
    m = 27 if p == 3 else p
    a = next(a for a in range(1, m) if a % p and (a ** 3 - u) % m == 0)
    return v // 3, u, a


def grid(p):
    A, B = PERTURBED[p]
    cells = [a + b for a in A for b in B]
    M = max(vp(c, p) for c in cells) + 3
    t = 1
    while min(a + t * p ** M + b for a in A for b in B) <= 0:
        t += 1
    A = [a + t * p ** M for a in A]
    return [[a + b for b in B] for a in A]


def check(p):
    y = grid(p)
    flat = [c for row in y for c in row]
    assert all(c > 0 for c in flat) and len(set(flat)) == 9
    assert all(y[i][j] + y[0][0] == y[i][0] + y[0][j] for i in range(3) for j in range(3))
    certs = [[certificate(c, p) for c in row] for row in y]
    D = gap_product(y)
    assert vp(D, p) == TARGET[p]
    return y, certs, D


def main():
    for p in (2, 3, 7, 13):
        A, B = TABLE[p]
        print(f'p = {p}: table offsets A = {A}, B = {B} give cells',
              [[a + b for b in B] for a in A], 'with v_p(gap product)', vp(gap_product(
                  [[a + b for b in B] for a in A]), p))
        y, certs, D = check(p)
        print(f'  sharp grid {y}, gap product {D}, v_{p} = {vp(D, p)}')
        print(f'  cells as p^(3k) u with cube seed a: {certs}')


def lean_block():
    out = []
    names = {2: 'Two', 3: 'Three', 7: 'Seven', 13: 'Thirteen'}
    for p in (2, 3, 7, 13):
        y, certs, D = check(p)
        mat = lambda f: '![' + ', '.join('![' + ', '.join(str(f(i, j)) for j in range(3)) + ']'
                                         for i in range(3)) + ']'
        out.append(f'def grid{names[p]} : Fin 3 → Fin 3 → ℤ := {mat(lambda i, j: y[i][j])}')
        out.append(f'def k{names[p]} : Fin 3 → Fin 3 → ℕ := {mat(lambda i, j: certs[i][j][0])}')
        out.append(f'def u{names[p]} : Fin 3 → Fin 3 → ℤ := {mat(lambda i, j: certs[i][j][1])}')
        out.append(f'def a{names[p]} : Fin 3 → Fin 3 → ℤ := {mat(lambda i, j: certs[i][j][2])}')
        out.append('')
    return '\n'.join(out)


if __name__ == '__main__':
    if '--lean' in sys.argv:
        print(lean_block())
    else:
        main()
