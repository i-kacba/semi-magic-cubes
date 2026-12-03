"""7-adic controls for the nine rectangle products, with cube-root branches. Exact integers.

Cells are y[i][j] = r[i] - c[j]. A cell is a 7-adic cube exactly when its valuation is 3k
and its unit part u is 1 or -1 mod 7; it then has three cube roots 7^k w omega^b, b = 0,1,2,
where w is the root congruent to +-1 mod 7 and omega is the cube root of unity congruent
to 2 mod 7. A grid fixes one branch b per cell. Any integer w' with w'^3 = u mod 7^K agrees
with one root mod 7^K. An edge known mod 7^K with valuation at most K-1 has a determined
fourth-power class (valuation, quadratic character of its unit part mod 7), since
Z_7^{*4} = {u : u mod 7 in {1,2,4}}. A product lies in 9 Q_7^{*4} (27 Q_7^{*4}) exactly
when its valuation is 0 mod 4 and its unit part is a square (non-square) mod 7.

Run: python3 -B edge_product_seven_adic.py          (checks, prints the 25 controls)
     python3 -B edge_product_seven_adic.py --lean   (prints the certificate block of
                                                      EdgeProductSevenAdic.lean)
"""
import sys
from itertools import permutations

P = 7
K = 120
MOD = P ** K
OMEGA = pow(2, P ** (K - 1), MOD)        # Teichmuller lift of 2, a primitive cube root of 1
assert (OMEGA ** 3 - 1) % MOD == 0 and OMEGA % P == 2
E3 = pow(3, -1, P ** (K - 1))            # cube root on 1 + 7 Z_7
PAIRS = [(0, 1), (0, 2), (1, 2)]
SQUARES = {1, 2, 4}


def v7(n):
    assert n != 0
    v = 0
    while n % P == 0:
        n //= P
        v += 1
    return v


def canonical_root(y):
    """(k, w): y = 343^k u with u = +-1 mod 7 and w = +-1 mod 7, w^3 = u mod 7^K."""
    k3 = v7(y)
    assert k3 % 3 == 0, 'valuation not a multiple of 3'
    u = y // P ** k3
    t = {1: 1, P - 1: -1}.get(u % P)
    assert t is not None, 'unit part is not a cube mod 7'
    w = t * pow(u * t % MOD, E3, MOD) % MOD
    assert (w ** 3 - u) % MOD == 0
    return k3 // 3, w


def roots_of(r, c, br):
    out = []
    for i in range(3):
        row = []
        for j in range(3):
            k, w = canonical_root(r[i] - c[j])
            row.append(P ** k * w * pow(OMEGA, br[i][j], MOD) % (P ** (K + k)))
        out.append(row)
    return out


def classes(r, c, br):
    """Nine classes (9, 27, or (v mod 4, unit mod 7)) and the constancy radius N."""
    y = [[ri - cj for cj in c] for ri in r]
    roots = roots_of(r, c, br)
    out, maxv = [], 0
    for (i, k) in PAIRS:
        row = []
        for (j, l) in PAIRS:
            es = [roots[i][l] - roots[i][j], roots[k][l] - roots[k][j],
                  roots[k][j] - roots[i][j], roots[k][l] - roots[i][l]]
            v, res = 0, 1
            for e in es:
                ve = v7(e)
                assert ve + 1 <= K
                maxv = max(maxv, ve)
                v += ve
                res = res * (e // P ** ve) % P
            if v % 4:
                row.append((v % 4, res))
            else:
                row.append(9 if res in SQUARES else 27)
        out.append(row)
    kappa = max(2 * v7(t) // 3 for row in y for t in row)
    radius = max(max(v7(t) for row in y for t in row) + 1, kappa + maxv + 1)
    return out, radius


def mask(cl):
    return tuple(int(cl[r][s] == 27) for r in range(3) for s in range(3))


def target_patterns():
    pats = {(0,) * 9: 'empty'}
    for i in range(3):
        for j in range(3):
            ri = [int(i in p) for p in PAIRS]
            cj = [int(j in p) for p in PAIRS]
            pats[tuple(ri[r] & cj[s] for r in range(3) for s in range(3))] = f'block row{i} col{j}'
            pats[tuple(ri[r] | cj[s] for r in range(3) for s in range(3))] = f'all but one, row{i} col{j}'
        ri = [int(i in p) for p in PAIRS]
        pats[tuple(ri[r] for r in range(3) for s in range(3))] = f'two rows through row{i}'
        pats[tuple(ri[s] for r in range(3) for s in range(3))] = f'two columns through col{i}'
    assert len(pats) == 25
    return pats


def positive_marks(r, c, radius):
    """Lift marks mod 7^radius to marks with 0 < y increasing along rows and columns."""
    B = P ** radius
    return ([ri % B + (100 + 10 * i) * B for i, ri in enumerate(r)],
            [cj % B + (50 - 3 * j) * B for j, cj in enumerate(c)])


def from_cross(x, br):
    """Marks and branch labels of the grid with cross roots x and multipliers omega^br."""
    x00, x01, x02, x10, x20 = x
    r = [x00 ** 3, x10 ** 3, x20 ** 3]
    c = [x00 ** 3 - t ** 3 for t in (x00, x01, x02)]
    lab = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            b = br[3 * i + j]
            if i == 0 or j == 0:          # the cross root itself is one of the three roots
                given = [x00, x10, x20][i] if j == 0 else [x00, x01, x02][j]
                k, w = canonical_root(r[i] - c[j])
                b0 = next(m for m in range(3)
                          if (P ** k * w * pow(OMEGA, m, MOD) - given) % (P ** (K - 5)) == 0)
                b = (b + b0) % 3
            lab[i][j] = b
    return r, c, lab


# One base grid per symmetry orbit: cross roots (x00, x01, x02, x10, x20) and multipliers.
BASES = {
    'empty': ([1127809247, -8294865371347396, -24736322916332540, 1457470566599374,
               -18202319390215], [0, 1, 0, 0, 2, 1, 2, 1, 0]),
    'block': ([1090283215, -5729282339921847, -9182971490, -210051569973, 3286531940441617],
              [2, 2, 0, 0, 0, 1, 0, 0, 1]),
    'two lines': ([1789364434, 544065242725, 11904865300, -1178104345771944, -864064702749],
                  [2, 0, 1, 2, 2, 2, 0, 0, 0]),
    'all but one': ([4986325445, -889022637564786, 17647285154467, -40624394236260741,
                     10911519000], [2, 1, 0, 2, 0, 1, 2, 0, 2]),
}


def main(out):
    targets = target_patterns()
    found = {}
    for name, (x, br) in BASES.items():
        r, c, lab = from_cross(x, br)
        cl, radius = classes(r, c, lab)
        assert all(t in (9, 27) for row in cl for t in row), (name, cl)
        out(f'base {name}: classes {cl}, branches {lab}, constant on marks + 7^{radius} Z_7^6')
        for tr in (False, True):
            rr, cc = (r, c) if not tr else ([-t for t in c], [-t for t in r])
            bb = lab if not tr else [[lab[j][i] for j in range(3)] for i in range(3)]
            for pr in permutations(range(3)):
                for pc in permutations(range(3)):
                    r2, c2 = [rr[i] for i in pr], [cc[j] for j in pc]
                    b2 = [[bb[i][j] for j in pc] for i in pr]
                    cl2, rad2 = classes(r2, c2, b2)
                    m = mask(cl2)
                    if m in targets and m not in found:
                        rp, cp = positive_marks(r2, c2, rad2)
                        clp, _ = classes(rp, cp, b2)
                        y = [[a - b for b in cp] for a in rp]
                        assert mask(clp) == m and clp == cl2
                        assert all(0 < y[i][j] < y[i][j + 1] for i in range(3) for j in range(2))
                        assert all(y[i][j] < y[i + 1][j] for i in range(2) for j in range(3))
                        assert len({t for row in y for t in row}) == 9
                        found[m] = (targets[m], rp, cp, b2)
    assert set(found) == set(targets)
    out(f'all {len(found)} labelled 3-adic patterns have positive 7-adic controls')
    ordered = sorted(found.items(), key=lambda t: (sum(t[0]), t[1][0]))
    for m, (label, rp, cp, b2) in ordered:
        out(f'  {sum(m)} {label}: r = {rp}, c = {cp}, branches = {b2}')
    return [(label, rp, cp, b2, classes(rp, cp, b2)[0]) for m, (label, rp, cp, b2) in ordered]


def lean_certificate(r, c, br, cl):
    """Data for `grid_realize`: minimal precision K and exact integer witnesses."""
    full = roots_of(r, c, br)

    def build(Kp):
        k, u, w = {}, {}, {}
        for i in range(3):
            for j in range(3):
                y = r[i] - c[j]
                k3 = v7(y)
                k[i, j], u[i, j] = k3 // 3, y // P ** k3
                w[i, j] = (full[i][j] // P ** k[i, j]) % P ** Kp
                assert (w[i, j] ** 3 - u[i, j]) % P ** Kp == 0 and w[i, j] % P != 0
        a = {ij: P ** k[ij] * w[ij] for ij in k}
        v, o, e, q, D, s = {}, {}, {}, {}, {}, {}
        for R, (i, kk) in enumerate(PAIRS):
            for C, (j, l) in enumerate(PAIRS):
                ed = [a[i, l] - a[i, j], a[kk, l] - a[kk, j], a[kk, j] - a[i, j], a[kk, l] - a[i, l]]
                Pr = 1
                for t, d in enumerate(ed):
                    if d == 0:
                        return None
                    v[R, C, t] = v7(d)
                    o[R, C, t] = d // P ** v[R, C, t]
                    if v[R, C, t] + 1 > Kp:
                        return None
                    Pr *= d
                D[R, C] = cl[R][C]
                X = D[R, C] ** 3 * Pr
                e[R, C] = v7(X) // 4
                U = X // P ** (4 * e[R, C])
                assert v7(X) % 4 == 0 and U % P in SQUARES
                s[R, C] = next(t for t in range(1, P) if (t ** 4 - U) % P == 0)
                q[R, C] = (U - s[R, C] ** 4) // P
        return k, u, w, v, o, D, e, q, s

    Kp = 2
    while (cert := build(Kp)) is None:
        Kp += 1
    return Kp, cert


def lean_block(controls):
    def mat(f):
        return '![' + ', '.join('![' + ', '.join(str(f(i, j)) for j in range(3)) + ']'
                                for i in range(3)) + ']'

    def mat4(f):
        return '![' + ', '.join('![' + ', '.join('![' + ', '.join(str(f(i, j, t)) for t in range(4))
                                                  + ']' for j in range(3)) + ']'
                                for i in range(3)) + ']'
    items = []
    for label, rp, cp, br, cl in controls:
        Kp, (k, u, w, v, o, D, e, q, s) = lean_certificate(rp, cp, br, cl)
        items.append('\n'.join([
            f'  -- {label}, branches {br}',
            '  { r := ![' + ', '.join(map(str, rp)) + '], c := ![' + ', '.join(map(str, cp)) + '],',
            f'    K := {Kp}, k := {mat(lambda i, j: k[i, j])},',
            f'    u := {mat(lambda i, j: u[i, j])},',
            f'    w := {mat(lambda i, j: w[i, j])},',
            f'    v := {mat4(lambda R, C, t: v[R, C, t])},',
            f'    o := {mat4(lambda R, C, t: o[R, C, t])},',
            f'    D := {mat(lambda R, C: D[R, C])}, e := {mat(lambda R, C: e[R, C])},',
            f'    a := {mat(lambda R, C: s[R, C])}, q := {mat(lambda R, C: q[R, C])} }}']))
    return 'def controls : List Control := [\n' + ',\n'.join(items) + '\n]'


if __name__ == '__main__':
    lean = '--lean' in sys.argv
    found = main((lambda *a: None) if lean else print)
    if lean:
        print(lean_block(found))
