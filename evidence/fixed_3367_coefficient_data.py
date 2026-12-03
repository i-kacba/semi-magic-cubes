"""Find finite-field group generators at the primes in the existing replay."""
from math import gcd

from fixed_3367_mw_sieve import H, K, ROWS, add, adjusted_image, mark_chart, multiples, point_charts

PRIMES = {
    H: (5, 11, 23, 53, 71, 73, 79, 83, 197, 223, 283, 313, 379),
    K-H: (5, 11, 29, 71, 73, 109, 131, 223, 397),
}


def basis(p, h):
    b = 4*(K-h)*pow(h, -1, p) % p
    squares = {}
    for y in range(p):
        squares.setdefault(y*y % p, []).append(y)
    points = [None] + [(x, y) for x in range(p)
                     for y in squares.get((x**3+(3*x-b)**2) % p, ())]

    def cycle(P):
        result = multiples(P, len(points), p, b)
        return result[:result.index(None, 1)]

    cycles = sorted(((cycle(P), P) for P in points), key=lambda row: -len(row[0]))
    for L, A in cycles:
        for R, B in reversed(cycles):
            if len(L)*len(R) == len(points):
                if len({add(P, Q, p, b) for P in L for Q in R}) == len(points):
                    return len(L), len(R), A or (0, 0), B or (0, 0)
    raise ValueError(f'No product basis for p={p}, h={h}')



def table(h, p, modulus):
    n, m, A, B = basis(p, h)
    kappa = 4*(K-h)*pow(h, -1, p) % p
    g, l = gcd(n, modulus), gcd(m, modulus)
    first = multiples(A if n != 1 else None, n-1, p, kappa)
    second = multiples(B if m != 1 else None, m-1, p, kappa)
    labels = {add(P, Q, p, kappa): i % g + g*(j % l)
              for i, P in enumerate(first) for j, Q in enumerate(second)}
    taus = [t for t in range(p) if (t**3-h) % p == 0]
    rows = ROWS if h == H else [tuple(-x for x in row[::-1]) for row in ROWS]
    marks = [mark_chart(row, p) for row in rows]
    columns = [tuple(labels[adjusted_image(*mark, tau, p, h, kappa)] for mark in marks)
               + (labels[0, kappa],) for tau in taus]
    allowed = set()
    for t, u in point_charts(p, h):
        code = 0
        for tau in taus:
            code = code*g*l + labels[adjusted_image(t, u, tau, p, h, kappa)]
        allowed.add(code)
    return (h, p, n, m, *A, *B), (g, l, columns, sorted(allowed))


def format_tuple(data):
    return '⟨' + ', '.join(map(str, data)) + '⟩'


def emit(h, primes, modulus, name):
    print(f'private def {name} : List (Place × Table) := [')
    for i, p in enumerate(primes):
        place, (g, l, columns, allowed) = table(h, p, modulus)
        signature = format_tuple((g, l, str(columns), str(allowed)))
        comma = ',' if i+1 < len(primes) else ']'
        print(f'  ({format_tuple(place)}, {signature}){comma}')


emit(H, PRIMES[H][:-1], 18, 'first18')
emit(K-H, PRIMES[K-H], 18, 'reflected18')
emit(H, (11, 53, 79, 223, 379), 6, 'first6')
