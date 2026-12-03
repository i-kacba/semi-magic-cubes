"""Two positive families on which the defect set T is bounded and the square class d is not.

Family A (genuine rational cube grids, six distinct positive values):
    P = (0, 0, g), Q_j = -x_j^3, with (x_j, y_j) on y^3 - x^3 = g = 7;
    (x_0,y_0) = (1,2), (x_1,y_1) = (17/38,73/38) fixed, (x_2,y_2) moving.
Family B (eight cubes, nine distinct positive values):
    control 1 with rows 0,1 fixed, row 2 = (x^3, y^3, y^3 + g_2) with (x,y) moving on
    y^3 - x^3 = g_1 = 165^3 - 72^3; the cell (2,2) is generically not a cube.

In both, all cell values are affine in X = x^3 (the moving cell value), so
    D = q(X) is a quadratic polynomial,
and the cubed pair products of every rational line are affine in X.

Checks (exact arithmetic):
  (F1) disc q != 0, q(0) != 0, q(-g) != 0  ->  D has 18 simple zeros on the gap curve,
       the double cover s^2 = d*D has genus 10, Faltings gives finitely many points per d.
  (F2) the integer N0 = product of all flex determinants and of the content minors is
       nonzero; on every sample point, every prime at which a normalized (primitive)
       rational line reduces to a flex tangent divides 6*N0.  A defect prime is such a
       prime (REPORT.md, Lemma 1.1), hence T is contained in the primes of 6*N0.
  (F3) the sample points give pairwise different square classes of D.
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import gcd, isqrt, prod
import common as c

I3 = range(3)


def lcm(a, b):
    return a * b // gcd(a, b)


def is_square(n):
    return n >= 0 and isqrt(n) ** 2 == n


def frac_cbrt(q):
    a, b = c.icbrt(q.numerator), c.icbrt(q.denominator)
    return None if a is None or b is None else Fr(a, b)


def grid_values(kind, pt, fixed):
    """Cell values M[i][j] as Fractions for the moving point pt = (x, y)."""
    x, y = pt
    if kind == 'A':
        g, (x0, y0), (x1, y1) = fixed
        row = [x0 ** 3, x1 ** 3, x ** 3]
        return [row, row[:], [y0 ** 3, y1 ** 3, y ** 3]]
    g1, g2, r0, r1 = fixed
    return [[Fr(v) ** 3 for v in r0], [Fr(v) ** 3 for v in r1],
            [x ** 3, y ** 3, y ** 3 + g2]]


def affine_cells(kind, fixed):
    """Cells as pairs (alpha, beta) meaning alpha + beta*X, X the moving cell value."""
    if kind == 'A':
        g, (x0, y0), (x1, y1) = fixed
        row = [(x0 ** 3, 0), (x1 ** 3, 0), (Fr(0), 1)]
        return [row, row[:], [(y0 ** 3, 0), (y1 ** 3, 0), (Fr(g), 1)]]
    g1, g2, r0, r1 = fixed
    return [[(Fr(v) ** 3, 0) for v in r0], [(Fr(v) ** 3, 0) for v in r1],
            [(Fr(0), 1), (Fr(g1), 1), (Fr(g1 + g2), 1)]]


def padd(p, q):
    return [a + b for a, b in zip(p + [0] * (len(q) - len(p)), q + [0] * (len(p) - len(q)))]


def pmul(p, q):
    out = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def D_poly(aff):
    """D = E2^2 - 4 S E3 as a polynomial in X, from P_i = M_i0 + Q_0, Q_0 = 0."""
    P = [[Fr(aff[i][0][0]), Fr(aff[i][0][1])] for i in I3]
    Q = [[Fr(0)], padd(P[0], [-Fr(aff[0][1][0]), -Fr(aff[0][1][1])]),
         padd(P[0], [-Fr(aff[0][2][0]), -Fr(aff[0][2][1])])]
    # consistency of the additive grid
    for i in I3:
        for j in I3:
            d = padd(P[i], [-t for t in Q[j]])
            d = d + [Fr(0)] * (2 - len(d))
            assert d[0] == aff[i][j][0] and d[1] == aff[i][j][1]
    e1 = lambda t: padd(padd(t[0], t[1]), t[2])
    e2 = lambda t: padd(padd(pmul(t[0], t[1]), pmul(t[0], t[2])), pmul(t[1], t[2]))
    e3 = lambda t: pmul(pmul(t[0], t[1]), t[2])
    neg = lambda t: [-a for a in t]
    S = padd(e1(P), neg(e1(Q)))
    E2 = padd(e2(P), neg(e2(Q)))
    E3 = padd(e3(P), neg(e3(Q)))
    D = padd(pmul(E2, E2), neg(pmul([Fr(4)], pmul(S, E3))))
    while D and D[-1] == 0:
        D.pop()
    return D


def line_forms(aff, perm):
    """The three cubed pair products of transversal perm as affine forms (alpha, beta)."""
    out = []
    for (i, k) in ((1, 2), (0, 2), (0, 1)):
        (a1, b1), (a2, b2) = aff[i][perm[k]], aff[k][perm[i]]
        assert b1 * b2 == 0
        out.append((a1 * a2, a1 * b2 + a2 * b1))
    return out


def N0_for(aff, perms):
    """Integer whose primes contain every possible flex-contact prime of the family."""
    dens = 1
    for row in aff:
        for a, b in row:
            dens = lcm(dens, Fr(a).denominator)
    n0 = dens
    for perm in perms:
        forms = [(a * dens ** 2, b * dens ** 2) for a, b in line_forms(aff, perm)]
        forms = [(int(a), int(b)) for a, b in forms]
        minors = [forms[i][0] * forms[j][1] - forms[i][1] * forms[j][0]
                  for i, j in combinations(I3, 2)]
        gm = gcd(gcd(minors[0], minors[1]), minors[2])
        assert gm != 0, 'line would be constant'
        n0 *= gm
        for s in I3:
            j, k = [t for t in I3 if t != s]
            det = forms[s][0] * (forms[j][1] - forms[k][1]) - forms[s][1] * (forms[j][0] - forms[k][0])
            assert det != 0, ('flex tangent inside the family', perm, s)
            n0 *= det
    return n0


def strip(n, m):
    """Remove from |n| every prime factor dividing m."""
    n = abs(n)
    while True:
        g = gcd(n, m)
        if g == 1:
            return n
        while n % g == 0:
            n //= g


def run(kind, fixed, points, perms, g_move):
    aff = affine_cells(kind, fixed)
    q = D_poly(aff)
    assert len(q) == 3
    disc = q[1] ** 2 - 4 * q[0] * q[2]
    qm = q[0] - q[1] * g_move + q[2] * g_move ** 2
    print(f'family {kind}: D = q(X), deg 2, disc q != 0: {disc != 0}, q(0) != 0: {q[0] != 0}, '
          f'q(-g) != 0: {qm != 0}')
    assert disc != 0 and q[0] != 0 and qm != 0
    n0 = N0_for(aff, perms)
    sf, rest = c.small_factor(n0, 10 ** 6)
    print(f'  N0 has {len(str(abs(n0)))} digits; primes below 10^6 dividing N0: {sorted(sf)}'
          f'{"" if rest == 1 else "; cofactor with " + str(len(str(rest))) + " digits"}')
    good = []
    for (x, y) in points:
        M = grid_values(kind, (x, y), fixed)
        vals = [v for row in M for v in row]
        if min(vals) <= 0:
            continue
        distinct = len(set(vals))
        den = 1
        for v in vals:
            den = lcm(den, v.denominator)
        den = lcm(den, x.denominator ** 3)
        k = c.icbrt(den) if c.icbrt(den) else den      # cube scaling keeps cubes cubes
        k3 = k ** 3
        Mi = [[int(v * k3) for v in row] for row in M]
        gall = 0
        for row in Mi:
            for v in row:
                gall = gcd(gall, v)
        roots = [[c.icbrt(v) for v in row] for row in Mi]
        ncubes = sum(r is not None for row in roots for r in row)
        P = [Mi[i][0] for i in I3]
        Q = [0, Mi[0][0] - Mi[0][1], Mi[0][0] - Mi[0][2]]
        S, E2, E3, D = c.invariants(P, Q)
        # value of q at X, rescaled
        X = x ** 3
        assert Fr(D, k3 ** 4) == q[0] + q[1] * X + q[2] * X * X
        # flex-contact primes of the normalized (primitive) lines of this grid
        left = 1
        for perm in perms:
            A = [Mi[i][perm[kk]] * Mi[kk][perm[i]] for (i, kk) in ((1, 2), (0, 2), (0, 1))]
            assert all(c.icbrt(a) is not None for a in A)
            cont = gcd(gcd(A[0], A[1]), A[2])
            A = [a // cont for a in A]
            assert (A[0] + A[1] - A[2]) ** 2 - 4 * A[0] * A[1] == D // cont ** 2
            for s_ in I3:
                j_, k_ = [t for t in I3 if t != s_]
                left *= strip(gcd(A[s_], A[j_] - A[k_]), 6 * n0)
        good.append((x, y, distinct, ncubes, D, left, k))
    print(f'  positive sample points: {len(good)} of {len(points)}')
    print(f'  distinct values / cubes: {sorted(set((t[2], t[3]) for t in good))}')
    bad = [t for t in good if t[5] != 1]
    print(f'  (F2) points with a flex-contact prime outside 6*N0: {len(bad)}')
    assert not bad
    # (F3) square classes
    cls = []
    for t in good:
        D = t[4]
        new = all(not is_square(D * E) for E in cls)
        if new:
            cls.append(D)
    print(f'  (F3) pairwise different square classes of D among the samples: {len(cls)} '
          f'(from {len(good)} points); signs: {sorted(set(1 if D > 0 else -1 for D in cls))}')
    print(f'  largest sample: D has {max(len(str(abs(t[4]))) for t in good)} digits')
    return good


def main():
    pts = {'A': [], 'B': []}
    for line in open(c.HERE / 'family_points.txt'):
        tag, g, x, y = line.split()
        pts[tag].append((Fr(x), Fr(y)))
    for tag in pts:
        pts[tag] = sorted(set(pts[tag]), key=lambda t: (t[0].denominator, t[0]))
    fixedA = (7, (Fr(1), Fr(2)), (Fr(17, 38), Fr(73, 38)))
    run('A', fixedA, pts['A'], c.PERMS, Fr(7))
    g1 = 165 ** 3 - 72 ** 3
    g2 = 618 ** 3 - 165 ** 3
    assert 178 ** 3 - 115 ** 3 == g1 and 619 ** 3 - 178 ** 3 == g2 and 678 ** 3 - 675 ** 3 == g1
    fixedB = (g1, g2, (72, 165, 618), (115, 178, 619))
    run('B', fixedB, pts['B'], [p for p in c.PERMS if p[2] == 2], Fr(g1))


if __name__ == '__main__':
    main()
