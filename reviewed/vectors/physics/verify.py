"""Exact controls for quartet phases, the split-prime lift, and determinant signs."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod
from pathlib import Path
import sys

VECTORS = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(VECTORS / 'foundations'), str(VECTORS / 'coble/dictionary')]
from check import cube_in_field, grids, icbrt, zcube
from dictionary import Quad, cof, det, grid_data, lift, matrix

I = tuple(range(3))
PERMS = tuple(permutations(I))
PAIRS = tuple(combinations(I, 2))
SEEDS = (VECTORS.parents[1] /
         '2026-11-29-read-https-lefttosolve-com-p-ca2093da/open-math-agents/.oma/'
         'semi-magic-cubes/seeds-20000.txt')


def valuation(n, p):
    n = Fraction(n)
    assert n
    a, b = n.numerator, n.denominator
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    while b % p == 0:
        b //= p
        e -= 1
    return e


def unit(n, p, modulus):
    n = Fraction(n) / Fraction(p)**valuation(n, p)
    return n.numerator * pow(n.denominator, -1, modulus) % modulus


def local_cube(n, p):
    if valuation(n, p) % 3:
        return False
    if p == 3:
        return unit(n, p, 9) in (1, 8)
    return pow(unit(n, p, p), (p-1)//gcd(p-1, 3), p) == 1


def split_exponent(D, p):
    e = valuation(D, p)
    if e % 2:
        return None
    d = D // p**e
    if pow(d % p, (p-1)//2, p) != 1:
        return None
    return e//2


def sqrt_mod(D, p, d, precision):
    power = p**(2*d)
    reduced = D // power
    root = next(r for r in range(1, p) if (r*r-reduced) % p == 0)
    inv = pow(2*root, -1, p)
    modulus = p
    for _ in range(precision-d-1):
        root += modulus * ((reduced-root*root)//modulus*inv % p)
        modulus *= p
    return root * p**d


def local_values(xs, D, p, d, branch):
    """Certify the valuation and first unit digit in the selected split branch."""
    precision = max(10, d+2)
    while True:
        r = branch * sqrt_mod(D, p, d, precision)
        vals = [x.a + x.b*r if isinstance(x, Quad) else x for x in xs]
        if all(v and (not isinstance(x, Quad) or not x.b or
                      valuation(v, p)+1 < valuation(x.b, p)+precision)
               for x, v in zip(xs, vals)):
            return vals
        precision *= 2


def smith(A, D, p, d, branch):
    entries = [x for row in A for x in row]
    minors = [x for row in cof(A) for x in row]
    v = [valuation(x, p) for x in local_values(entries + minors + [det(A)], D, p, d, branch)]
    first, second, third = min(v[:9]), min(v[9:18]), v[18]
    return first, second-first, third-second


def diagonal_integral(A, evaluated, p):
    """Reach integral entries with the minimum possible total determinant shift."""
    n = [[valuation(t, p) for t in row] for row in evaluated]
    perm = min(PERMS, key=lambda pi: sum(n[i][pi[i]] for i in I))
    col = [0]*3
    for _ in I:
        for i, j in product(I, repeat=2):
            col[j] = max(col[j], col[i]+n[i][perm[i]]-n[i][perm[j]])
    res = [[A[i][perm[j]]*Fraction(p)**(col[j]-col[i]-n[i][perm[i]])
            for j in I] for i in I]
    assert min(n[i][perm[j]]+col[j]-col[i]-n[i][perm[i]] for i, j in product(I, repeat=2)) == 0
    return res


def defects(z, u, D, p, d):
    vals = local_values([z, z.conj()], D, p, d, 1)
    x, y = [valuation(v, p) for v in vals]
    assert x+y == 3*valuation(u, p)
    assert (x != y) == (3*valuation(u, p) > 2*d)
    assert (x % 3 != 0) == (2*d % 3 != 0 and 3*valuation(u, p) > 2*d)
    return x % 3


def local_grid(P, Q, M, M_lift, D, primes, stats, examples, label):
    S, E2, _, _ = grid_data(P, Q)
    rho = Quad(Fraction(E2, 2*S), Fraction(1, 2*S), D)
    V = [list(row) for row in zip(*lift(tuple(map(Fraction, P)), tuple(map(Fraction, Q)),
                                      Quad(Fraction(0), Fraction(1), D))[3:])]
    a0, b1, b2 = P[1]-rho, rho-Q[1], rho-Q[2]
    t = b1*b2/a0
    Y = [[scale*x for x in row] for scale, row in zip([t, 1, 1], V)]
    assert det(Y) == S
    Cf = cof(Y)
    assert all(Y[i][j]*Cf[i][j] == M_lift[i][j] for i, j in product(I, repeat=2))
    for j, k in product(I, repeat=2):
        assert sum(V[i][j].conj()*M_lift[i][0]*V[i][k] for i in I) == (
            Fraction(S*M_lift[0][0], M_lift[0][j]) if j == k else 0)
    offsets = [P[i]-rho for i in I] + [rho-Q[j] for j in I]
    qs = []
    for i, j in product(I, repeat=2):
        bc = prod(M[i][k] for k in I if k != j)
        ac = prod(M[k][j] for k in I if k != i)
        u = zcube(bc*ac)
        if u is not None:
            qs.append((Quad(Fraction(bc+ac-S*M[i][j], 2), Fraction(1, 2), D), u))
    for p in primes:
        d = split_exponent(D, p)
        if d is None:
            continue
        residues = [defects(z, u, D, p, d) for z, u in qs]
        stats['split quartet checks'] += len(residues)
        all_cubes = all(local_cube(x, p) for row in M for x in row)
        primitive = any(x % p for row in M for x in row)
        s = valuation(S, p)
        for branch in (-1, 1):
            values = local_values([x for row in V for x in row] +
                                  [x for row in Y for x in row] + offsets, D, p, d, branch)
            v = [values[3*i:3*i+3] for i in I]
            y = [values[9+3*i:12+3*i] for i in I]
            w = [valuation(x, p) for x in values[18:]]
            if min(w) < 0:
                pole = -w[0]
                assert w == [-pole]*6
                types = smith(V, D, p, d, branch)
                assert types[0] == 0
                if primitive:
                    assert types == (0, pole, s)
                stats['pole branch'] += 1
            else:
                a = diagonal_integral(Y, y, p)
                types = smith(a, D, p, d, branch)
                assert sum(types) == s-min(w)
                if primitive:
                    assert min(w) == 0
                    assert types == (0, 0, s)
            stats['split branch Smith checks'] += 1
            if d == 0:
                stats['good branch checks'] += 1
                if min(w) < 0:
                    assert pole == s
                else:
                    for off, row in zip(w, [*M, *zip(*M)]):
                        assert off in (0, valuation(prod(row), p))
                if all_cubes:
                    stats['all nine are local cubes, good branch'] += 1
                    assert all(valuation(x, p) % 3 == 0 for row in v for x in row)
                    if any(not local_cube(x, p) for row in v for x in row):
                        stats['good branch with noncube entry'] += 1
                        if s == 0 and all(valuation(x, p) == 0 for row in v for x in row):
                            vals = [[unit(x, p, p if p != 3 else 9) for x in row] for row in v]
                            examples.setdefault('unit counterexample', (label, p, branch, vals))
            elif all_cubes and any(valuation(x, p) % 3 for row in v for x in row):
                stats['bad branch with noncube valuation'] += 1
                if s == 0:
                    vals = [[valuation(x, p) for x in row] for row in v]
                    examples.setdefault('bad valuation counterexample', (label, p, branch, vals))


def triangle_values(M, pi):
    return [M[i][pi[j]]*M[j][pi[i]] for i, j in ((1, 2), (0, 2), (0, 1))]


def triangles(M, D, stats):
    for pi in PERMS:
        a, b, c = A = triangle_values(M, pi)
        L = [2*x-sum(A) for x in A]
        assert all(l*l-4*A[(i+1)%3]*A[(i+2)%3] == D for i, l in enumerate(L))
        z = [Quad(l/2, Fraction(1, 2), D) for l in L]
        assert prod(z) == prod(A)
        w = (z[2].conj()/a, z[1]/a)
        assert 1+sum(w) == 0
        assert [x*x.conj() for x in w] == [b/a, c/a]
        roots = [zcube(int(x)) for x in A]
        if None not in roots:
            stats['complete transversals'] += 1
            assert [r**3 for r in roots] == A
            cube_flags = [cube_in_field((int(8*x.a), int(8*x.b)), 4*roots[(i+1)%3]*roots[(i+2)%3], int(D))
                          for i, x in enumerate(z)]
            assert sum(cube_flags) != 2
            if len(set(A)) == 3:
                assert sum(cube_flags) < 2
            stats['cube quartets on complete triangles'] += sum(cube_flags)
            stats['checked pair-product roots'] += 3
        if D < 0:
            for i, l in enumerate(L):
                cosine2 = l*l/(4*A[(i+1)%3]*A[(i+2)%3])
                assert 0 <= cosine2 < 1
                stats['exact angle tests'] += 1
                if cosine2 in (0, Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
                    stats['rational angles'] += 1
                    assert None in roots
        stats['triangle phase identities'] += 1


def interval_sign(M, power):
    """Enclose the six determinant terms by scaled integer cube-root bounds."""
    for k in range(1, 50):
        scale = 10**k
        lo = [[icbrt(m**power*scale**3) for m in row] for row in M]
        hi = [[r+1 for r in row] for row in lo]
        lower = upper = 0
        for pi in PERMS:
            odd = sum(pi[i] > pi[j] for i, j in PAIRS) % 2
            a, b = prod(lo[i][pi[i]] for i in I), prod(hi[i][pi[i]] for i in I)
            lower += -b if odd else a
            upper += -a if odd else b
        if lower > 0 or upper < 0:
            return 1 if lower > 0 else -1
    raise AssertionError("Inconclusive signed determinant bound")


def rational_grid(P, Q, stats, examples, primes, label, check_real=True):
    D = grid_data(P, Q)[-1]
    M = [[p-q for q in Q] for p in P]
    local_grid(P, Q, M, matrix(P, Q), D, primes, stats, examples, label)
    if check_real:
        f = lambda x: [list(map(Fraction, r)) for r in x]
        triangles(f(M), Fraction(D), stats)
        T = [[p-q for q in sorted(Q, reverse=True)] for p in sorted(P)]
        identity = triangle_values(T, I)
        assert len(set(identity)) == 3
        assert det(T) == 0 and interval_sign(T, 1) == interval_sign(T, 2) == 1
        stats['sorted determinant checks'] += 1
        stats['sign D<0'] += D < 0
    return M


def eisenstein(stats):
    w = Quad(Fraction(-1, 2), Fraction(1, 2), -3)
    roots = [[w*0-10, -2+2*w, 2-2*w], [4-4*w, -7+w, -8+w],
             [-4+4*w, 1-8*w, 1-7*w]]
    # The shared quadratic type supports multiplication via x*x*x.
    items = [(r*r*r, r) for row in roots for r in row]
    P = [0, 297-216*w, 513+216*w]
    Q = [1000, 489+168*w, 321-168*w]
    M = [[p-q for q in Q] for p in P]
    roots = [[next(r for m, r in items if m == x) for x in row] for row in M]
    _, _, _, D = grid_data(P, Q)
    assert D == -106875777024
    # Embed the actual signed grid into Q_p at p split in both quadratic fields.
    reductions = 0
    for p in (13, 43, 61, 67, 73, 79, 97):
        if split_exponent(int(D.a), p) is None:
            continue
        for e in (-1, 1):
            r = e*sqrt_mod(-3, p, 0, 16)
            values = [x.a+x.b*r if isinstance(x, Quad) else x for x in [*P, *Q]]
            reduced_M = [[i-j for j in values[3:]] for i in values[:3]]
            assert all(local_cube(x, p) for row in reduced_M for x in row)
            rational_grid(tuple(map(int, values[:3])), tuple(map(int, values[3:])), stats, {},
                          [p], 'Eisenstein reduction', check_real=False)
            reductions += 1
    # Store coefficients as pairs in the relative quadratic algebra.
    for pi in PERMS:
        A = triangle_values(M, pi)
        R = triangle_values(roots, pi)
        assert all(r*r*r == a for a, r in zip(A, R))
        L = [2*x-sum(A) for x in A]
        assert all(l*l-4*A[(i+1)%3]*A[(i+2)%3] == D for i,l in enumerate(L))
        z = [(l*Fraction(1, 2), Fraction(1, 2)) for l in L]
        def multiply(x, y):
            return x[0]*y[0]+D*x[1]*y[1], x[0]*y[1]+x[1]*y[0]
        assert multiply(multiply(*z[:2]), z[2]) == (prod(A), 0)
    print('Eisenstein full control: 6 exact phase-product checks, split embeddings tested:', reductions)


def fermat_torsion_checks():
    # The reduction bounds for torsion on the Fermat cubic over Q(omega).
    def points(p, k):
        square = Counter(x*x % p for x in range(p))
        return 1 + sum(square[(x**3+k) % p] for x in range(p))
    untwisted = [points(p, 16) for p in (7, 13)]
    twisted = [points(7, 16*4*4), points(13, 16*3*3)]
    assert untwisted == [9, 9] and twisted == [3, 12]
    print('Fermat cubic torsion bounds at split primes:', untwisted, twisted)


def main():
    stats, examples = Counter(), {}
    primes = [p for p in range(3, 98, 2) if all(p % i for i in range(2, isqrt(p)+1))]
    seeds = Path(sys.argv[1]) if len(sys.argv) > 1 else SEEDS
    for n, (P, Q) in enumerate(grids(seeds, 400), 1):
        M = rational_grid(P, Q, stats, examples, primes, n)
        if n == 1:
            assert M[2][2] == 543202659 and zcube(M[2][2]) is None
            assert sum(zcube(x) is not None for row in M for x in row) == 8
    assert n == 400
    print('400 distinct eight-cube grids:', dict(sorted(stats.items())))
    print('Local examples from seeds:', examples)

    # In the real cubic completion the missing root is t in Q[t]/(t^3-M[2][2]).
    # Every side product uses t zero or one times. All displayed phase identities
    # already hold over Q, and cubing each of those monomials uses the relation.
    P = (0, 1147627, 307173627)
    Q = (-373248, -4492125, -236029032)
    D = grid_data(P, Q)[-1]
    M = [[p-q for q in Q] for p in P]
    roots = [[(zcube(x), 0) if zcube(x) is not None else (1, 1) for x in row] for row in M]
    for pi in PERMS:
        for i, j in PAIRS:
            (a, ea), (b, eb) = roots[i][pi[j]], roots[j][pi[i]]
            assert (a*b)**3*M[2][2]**(ea+eb) == M[i][pi[j]]*M[j][pi[i]]
    assert D < 0 and interval_sign(M, 1) == interval_sign(M, 2) == 1
    print('Real cubic full control: 18 exact root-monomial checks, 6 phase products (first seed), determinant signs +,+.')

    # Construct a second counterexample with a split discriminant prime, using p=5:
    # units are all cubes and the only nonunit cell has value 5^3.
    witness = None
    for r, s, t, u in product(range(1, 10), repeat=4):
        P, Q = (0, r, s), (-125, -t, -u)
        M = [[i-j for j in Q] for i in P]
        D = grid_data(P, Q)[-1]
        if (len(set(sum(M, []))) != 9 or not D or split_exponent(D, 5) != 1
                or grid_data(P, Q)[0] % 5 == 0 or sum(x%5 == 0 for x in sum(M, [])) != 1):
            continue
        candidates = {}
        rational_grid(P, Q, Counter(), candidates, [5], (P, Q, D), check_real=False)
        if 'bad valuation counterexample' in candidates:
            witness = candidates
            break
    assert witness
    print('Explicit split bad-prime counterexample:', witness)
    eisenstein(Counter())
    fermat_torsion_checks()


if __name__ == '__main__':
    main()
