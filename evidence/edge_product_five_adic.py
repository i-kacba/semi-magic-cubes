"""5-adic controls for the nine rectangle products. Exact integer arithmetic only.

Cells are y[i][j] = r[i] - c[j] with integer marks. A cell with 5-adic valuation 3k
and unit part u is a 5-adic cube (cubing is bijective on Z_5^*); its root is 5^k w
where w^3 = u in Z_5, and any integer w with w^3 = u mod 5^K agrees with that root
mod 5^K. An edge difference known mod 5^K with valuation at most K-1 has a determined
fourth-power class (valuation, unit mod 5), since 1+5Z_5 = Z_5^{*4}. A product lies
in 9 Q_5^{*4} (27 Q_5^{*4}) exactly when its valuation is 0 mod 4 and its unit part
is 4 (2) mod 5.

Run: python3 -B edge_product_five_adic.py          (checks, prints the 25 controls)
     python3 -B edge_product_five_adic.py --lean   (prints the certificate block of
                                                     EdgeProductFiveAdic.lean)
"""
import sys
from itertools import permutations

K = 120                            # working 5-adic precision of the unit parts of roots
MOD = 5 ** K
PAIRS = [(0, 1), (0, 2), (1, 2)]   # pair order 01, 02, 12 for rows and columns


def v5(n):
    assert n != 0
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    return v


def cube_root(y):
    """(k, w): y = 125^k u, 5 does not divide u, w^3 = u mod 5^K."""
    k3 = v5(y)
    assert k3 % 3 == 0, 'cell is not a 5-adic cube'
    u = y // 5 ** k3
    w = pow(u % MOD, pow(3, -1, 4 * 5 ** (K - 1)), MOD)
    assert (w ** 3 - u) % MOD == 0
    return k3 // 3, w


def classes(r, c):
    """Nine classes (9, 27, or (v mod 4, unit mod 5)) and the constancy radius N."""
    y = [[ri - cj for cj in c] for ri in r]
    roots = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            k, w = cube_root(y[i][j])
            roots[i][j] = 5 ** k * w      # known mod 5^(K+k)
    out, maxv = [], 0
    for (i, k) in PAIRS:
        row = []
        for (j, l) in PAIRS:
            es = [roots[i][l] - roots[i][j], roots[k][l] - roots[k][j],
                  roots[k][j] - roots[i][j], roots[k][l] - roots[i][l]]
            v, res = 0, 1
            for e in es:
                ve = v5(e)
                assert ve + 1 <= K
                maxv = max(maxv, ve)
                v += ve
                res = res * (e // 5 ** ve) % 5
            cl = (v % 4, res)
            row.append({(0, 4): 9, (0, 2): 27}.get(cl, cl))
        out.append(row)
    kappa = max(2 * v5(t) // 3 for row in y for t in row)
    radius = max(max(v5(t) for row in y for t in row) + 1, kappa + maxv + 1)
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
    """Lift marks mod 5^radius to marks with 0 < y increasing along rows and columns."""
    B = 5 ** radius
    return ([ri % B + (100 + 10 * i) * B for i, ri in enumerate(r)],
            [cj % B + (50 - 3 * j) * B for j, cj in enumerate(c)])


# One base grid per symmetry orbit, found on explicit 5-adic residue trees.
BASES = {
    'empty': ([228515750, 5382031375, 4278515750], [31, 6203250, 328]),
    'block': ([45320, 91, 319], [47, 333, 28570]),
    'two lines': ([9425680, 5305, 24414925680], [22, 124268441305, 105469613180]),
    'all but one': ([13428056652500, 1396911943371250, 9750],
                    [15500, 355499589855625, 1150402500]),
}


def main(out):
    targets = target_patterns()
    found = {}
    for name, (r, c) in BASES.items():
        cl, radius = classes(r, c)
        assert all(t in (9, 27) for row in cl for t in row), (name, cl)
        out(f'base {name}: classes {cl}, constant on marks + 5^{radius} Z_5^6')
        for tr in (False, True):
            rr, cc = (r, c) if not tr else ([-t for t in c], [-t for t in r])
            for pr in permutations(range(3)):
                for pc in permutations(range(3)):
                    r2, c2 = [rr[i] for i in pr], [cc[j] for j in pc]
                    cl2, rad2 = classes(r2, c2)
                    m = mask(cl2)
                    if m in targets and m not in found:
                        rp, cp = positive_marks(r2, c2, rad2)
                        clp, _ = classes(rp, cp)
                        y = [[a - b for b in cp] for a in rp]
                        assert mask(clp) == m and clp == cl2
                        assert all(0 < y[i][j] < y[i][j + 1] for i in range(3) for j in range(2))
                        assert all(y[i][j] < y[i + 1][j] for i in range(2) for j in range(3))
                        assert len({t for row in y for t in row}) == 9
                        found[m] = (targets[m], rp, cp)
    assert set(found) == set(targets)
    out(f'all {len(found)} labelled 3-adic patterns have positive 5-adic controls')
    ordered = sorted(found.items(), key=lambda t: (sum(t[0]), t[1][0]))
    for m, (label, rp, cp) in ordered:
        out(f'  {sum(m)} {label}: r = {rp}, c = {cp}')
    return [(label, rp, cp, classes(rp, cp)[0]) for m, (label, rp, cp) in ordered]


def lean_certificate(r, c, cl):
    """Data for `grid_realize`: minimal precision K and exact integer witnesses."""
    def build(Kp):
        k, u, w = {}, {}, {}
        for i in range(3):
            for j in range(3):
                y = r[i] - c[j]
                k3 = v5(y)
                k[i, j], u[i, j] = k3 // 3, y // 5 ** k3
                w[i, j] = cube_root(y)[1] % 5 ** Kp
                assert (w[i, j] ** 3 - u[i, j]) % 5 ** Kp == 0 and w[i, j] % 5 != 0
        a = {ij: 5 ** k[ij] * w[ij] for ij in k}
        v, o, e, q, D = {}, {}, {}, {}, {}
        for R, (i, kk) in enumerate(PAIRS):
            for C, (j, l) in enumerate(PAIRS):
                ed = [a[i, l] - a[i, j], a[kk, l] - a[kk, j], a[kk, j] - a[i, j], a[kk, l] - a[i, l]]
                P = 1
                for t, d in enumerate(ed):
                    if d == 0:
                        return None
                    v[R, C, t] = v5(d)
                    o[R, C, t] = d // 5 ** v[R, C, t]
                    if v[R, C, t] + 1 > Kp:
                        return None
                    P *= d
                D[R, C] = cl[R][C]
                X = D[R, C] ** 3 * P
                e[R, C] = v5(X) // 4
                assert v5(X) % 4 == 0 and (X // 5 ** v5(X)) % 5 == 1
                q[R, C] = (X // 5 ** (4 * e[R, C]) - 1) // 5
        return k, u, w, v, o, D, e, q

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
    for label, rp, cp, cl in controls:
        Kp, (k, u, w, v, o, D, e, q) = lean_certificate(rp, cp, cl)
        items.append('\n'.join([
            f'  -- {label}',
            '  { r := ![' + ', '.join(map(str, rp)) + '], c := ![' + ', '.join(map(str, cp)) + '],',
            f'    K := {Kp}, k := {mat(lambda i, j: k[i, j])},',
            f'    u := {mat(lambda i, j: u[i, j])},',
            f'    w := {mat(lambda i, j: w[i, j])},',
            f'    v := {mat4(lambda R, C, t: v[R, C, t])},',
            f'    o := {mat4(lambda R, C, t: o[R, C, t])},',
            f'    D := {mat(lambda R, C: D[R, C])}, e := {mat(lambda R, C: e[R, C])},',
            f'    q := {mat(lambda R, C: q[R, C])} }}']))
    return 'def controls : List Control := [\n' + ',\n'.join(items) + '\n]'


if __name__ == '__main__':
    lean = '--lean' in sys.argv
    found = main((lambda *a: None) if lean else print)
    if lean:
        print(lean_block(found))
