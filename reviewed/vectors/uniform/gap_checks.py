"""Checks for REPORT.md sections 3 and 4 (gap structure, six-line rigidity).

(G1) Six-line rigidity.  F_3-linear system: cell classes eps_ij and line classes theta_pi
     with eps_a + eps_b = theta_pi for the three off-transversal pairs of each transversal.
     Solution space has dimension 1 (all cells in one class): a rational point of any
     twist of the six-line variety with nonzero cells is a cube grid up to one scalar.
(G2) Gap points and the Klein partner on the 400 eight-cube controls (exact arithmetic):
     every full cube row (c0,c1,c2) gives points on x^3 - y^3 = g01 and x^3 - y^3 = g12
     with x(R) = y(R'); the partner row (-g M2, -g g', g' M0)/M1 has the same gaps.
     Also the twist data: number of primes in the cube-free parts of the column gaps.
(G3) The exceptional elliptic coset of W (four rows with one Phi), over F_p:
       r_Y  = (-2, -1, -x^3/y^3)          r_X  = (-x^3/y^3, -1/y^3, -2/y^3)
       r_i  = (1/y^3, x^3/y^3, 1)         r_ii = (-y^3/x^3, 1/x^3, -1/(x^3 y^3))
     on x^3 - y^3 = 1: common gaps (1, -1/y^3), all entries cubes once 2 is a cube,
     and every triple of rows has two equal or two opposite cells.
(G4) Tangency form of the defect criterion on the controls:
     D = (g'(Q_j) - f'(P_i))^2  mod  M_ij   for every cell.
"""
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, product
import common as c

I3 = range(3)


def rank_mod3(rows):
    rows = [r[:] for r in rows]
    rk = 0
    ncol = len(rows[0])
    for col in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % 3), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = 1 if rows[rk][col] % 3 == 1 else 2
        rows[rk] = [(v * inv) % 3 for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % 3:
                f = rows[i][col]
                rows[i] = [(a - f * b) % 3 for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def g1():
    eqs = []
    for n, perm in enumerate(c.PERMS):
        for (i, k) in combinations(I3, 2):
            row = [0] * 15
            row[3 * i + perm[k]] += 1
            row[3 * k + perm[i]] += 1
            row[9 + n] -= 1
            eqs.append(row)
    rk = rank_mod3(eqs)
    print(f'(G1) six-line system: 18 equations, 15 unknowns, rank {rk}, solution space dimension {15 - rk}')
    assert 15 - rk == 1
    # the constant vector solves it
    sol = [1] * 9 + [2] * 6
    assert all(sum(a * b for a, b in zip(e, sol)) % 3 == 0 for e in eqs)


def cubefree_omega(n):
    f, rest = c.small_factor(n, 10 ** 6)
    w = sum(1 for p, e in f.items() if e % 3)
    return w, rest


def g2_g4():
    stats = Counter()
    om = Counter()
    for P, Q in c.controls(400):
        M = c.cells(P, Q)
        S, E2, E3, D = c.invariants(P, Q)
        g01, g12 = Q[0] - Q[1], Q[1] - Q[2]
        for i in I3:
            roots = [c.icbrt(v) for v in M[i]]
            assert M[i][1] - M[i][0] == g01 and M[i][2] - M[i][1] == g12
            if None in roots:
                continue
            stats['full cube rows'] += 1
            c0, c1, c2 = roots
            assert c1 ** 3 - c0 ** 3 == g01 and c2 ** 3 - c1 ** 3 == g12
            m0, m1, m2 = (Fr(v) for v in M[i])
            part = [-g01 * m2 / m1, -Fr(g01 * g12) / m1, g12 * m0 / m1]
            assert part[1] - part[0] == g01 and part[2] - part[1] == g12
            # the partner of the partner is the row itself
            back = [-g01 * part[2] / part[1], -Fr(g01 * g12) / part[1], g12 * part[0] / part[1]]
            assert back == [m0, m1, m2]
            stats['partner rows with all entries positive'] += all(v > 0 for v in part)
        w1, r1 = cubefree_omega(g01)
        w2, r2 = cubefree_omega(g12)
        om[(w1 + (r1 > 1), w2 + (r2 > 1))] += 1
        stats['gap is a cube'] += (c.icbrt(g01) is not None) + (c.icbrt(g12) is not None)
        # (G4)
        for i in I3:
            for j in I3:
                fp = 1
                gp = 1
                for k in I3:
                    if k != i:
                        fp *= P[i] - P[k]
                    if k != j:
                        gp *= Q[j] - Q[k]
                assert (D - (gp - fp) ** 2) % M[i][j] == 0
                stats['G4 cells'] += 1
    print('(G2)', dict(stats))
    print('     lower bounds (omega(cubefree g01), omega(cubefree g12)) distribution:',
          dict(sorted(om.items())))
    print(f"(G4) D = (g'(Q_j) - f'(P_i))^2 mod M_ij on {stats['G4 cells']} cells: all hold")


def g3(p=109):
    assert p % 3 == 1
    cubes = {pow(z, 3, p) for z in range(1, p)}
    assert 2 in cubes, 'choose p with 2 a cube'
    inv = lambda z: pow(z, -1, p)
    npts = 0
    pat = Counter()
    for x in range(1, p):
        for y in range(1, p):
            if (x ** 3 - y ** 3 - 1) % p:
                continue
            X, Y = pow(x, 3, p), pow(y, 3, p)
            G = (-inv(Y)) % p
            rows = {
                'Y': [-2 % p, -1 % p, (-X * inv(Y)) % p],
                'X': [(-X * inv(Y)) % p, (-inv(Y)) % p, (-2 * inv(Y)) % p],
                'i': [inv(Y), X * inv(Y) % p, 1],
                'ii': [(-Y * inv(X)) % p, inv(X), (-inv(X * Y)) % p],
            }
            for r in rows.values():
                assert (r[1] - r[0] - 1) % p == 0 and (r[2] - r[1] - G) % p == 0
                assert all(v in cubes for v in r)
            # Klein partners: X = iota(Y), ii = iota(i)   (m -> -G/m)
            assert rows['X'][1] == (-G * inv(rows['Y'][1])) % p
            assert rows['ii'][1] == (-G * inv(rows['i'][1])) % p
            npts += 1
            # identical coincidences (hold at every point, hence on the whole coset)
            assert rows['Y'][2] == rows['X'][0]                     # equal pair in {Y, X, *}
            assert (rows['i'][1] + rows['Y'][2]) % p == 0           # opposite pair in {Y, i, *}
            assert (rows['Y'][1] + rows['i'][2]) % p == 0
            assert (rows['i'][0] + rows['X'][1]) % p == 0           # opposite pair in {X, i, *}
            for tri in combinations(rows, 3):
                pat[tri] += 1
    print(f'(G3) p = {p}: {npts} points of x^3 - y^3 = 1 with xy != 0; four cube rows with common gaps')
    print('     identities Y[2] = X[0], i[1] = -Y[2], Y[1] = -i[2], i[0] = -X[1] hold at every point;')
    print('     each of the 4 triples of rows contains two of the rows Y, X, i, so it has an equal or opposite pair')


if __name__ == '__main__':
    g1()
    g2_g4()
    g3()
