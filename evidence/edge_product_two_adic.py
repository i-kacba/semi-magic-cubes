"""2-adic controls for the nine rectangle products. Exact integer arithmetic only.

Cells are y[i][j] = r[i] - c[j] with integer marks. A cell with 2-adic valuation 3k
and odd part u is a 2-adic cube; its root is 2^k w where w^3 = u in Z_2, and any
integer w with w^3 = u mod 2^K agrees with that root mod 2^K. Each of the 18 edge
differences is known mod 2^(K+min k); its fourth-power class (valuation, odd part
mod 16) is read off when its valuation is at most K-4, since 1+16Z_2 = Z_2^{*4}.
The product of the four edges of a rectangle is in 9 Q_2^{*4} (27 Q_2^{*4}) exactly
when its valuation is 0 mod 4 and its odd part is 9 (11) mod 16.

Run: python3 -B edge_product_two_adic.py          (checks, prints the 25 controls)
     python3 -B edge_product_two_adic.py --lean   (prints the certificate block of
                                                    EdgeProductTwoAdic.lean)
"""
import sys

from itertools import permutations

K = 400                       # working 2-adic precision of the odd parts of roots
PAIRS = [(0, 1), (0, 2), (1, 2)]   # pair order 01, 02, 12 for rows and columns


def v2(n):
    assert n != 0
    return (n & -n).bit_length() - 1


def cube_root(y):
    """(k, w): y = 8^k u, u odd, w^3 = u mod 2^K, so the 2-adic root is 2^k w + O(2^(K+k))."""
    k3 = v2(y)
    assert k3 % 3 == 0, 'cell is not a 2-adic cube'
    u = y >> k3
    w = pow(u % (1 << K), pow(3, -1, 1 << (K - 2)), 1 << K)
    assert (w ** 3 - u) % (1 << K) == 0
    return k3 // 3, w


def fourth_class(x):
    """(v mod 4, odd part mod 16) of a nonzero 2-adic integer given exactly enough."""
    v = v2(x)
    return v % 4, (x >> v) % 16


def classes(r, c):
    y = [[ri - cj for cj in c] for ri in r]
    assert all(t != 0 for row in y for t in row)
    roots, prec = [], []
    for row in y:
        rr, pp = [], []
        for t in row:
            k, w = cube_root(t)
            rr.append(w << k)
            pp.append(K + k)
        roots.append(rr)
        prec.append(pp)

    def edge(p, q):
        (i, j), (k, l) = p, q
        d = roots[k][l] - roots[i][j]
        assert d != 0 and v2(d) + 4 <= min(prec[i][j], prec[k][l])
        return d

    out, maxv = [], 0
    for (i, k) in PAIRS:
        row = []
        for (j, l) in PAIRS:
            es = [edge((i, j), (i, l)), edge((k, j), (k, l)),
                  edge((i, j), (k, j)), edge((i, l), (k, l))]
            maxv = max(maxv, *(v2(e) for e in es))
            P = es[0] * es[1] * es[2] * es[3]
            cl = fourth_class(P)
            row.append({(0, 9): 9, (0, 11): 27}.get(cl, cl))
            # Independent check through the slope z = n/m^2 of the rectangle.
            a, b, cc, d = roots[i][j], roots[i][l], roots[k][j], roots[k][l]
            m, n = b + cc - a - d, b * b + cc * cc - a * a - d * d
            assert z_class(m, n) == row[-1]
        out.append(row)
    kappa = max(2 * v2(t) // 3 for row in y for t in row)
    radius = max(max(v2(t) for row in y for t in row) + 1, kappa + maxv + 4)
    return out, radius


def z_class(m, n):
    """Class predicted by the slope criterion: 27, 9, or None."""
    vm, vn = v2(m), v2(n)
    vz = vn - 2 * vm
    unit = (n >> vn) * pow(m >> vm, -2, 1 << 8) % (1 << 8)
    if vz == 0:
        return 27 if unit % 32 in (1, 31) else 9 if unit % 32 in (11, 21) else None
    if vz <= -3 and vz % 2 and unit % 8 in (3, 5):
        return 9
    return None


def slope_table():
    """Residue facts behind the slope criterion; P/(m^4/12) = 1+3z^2."""
    for z in range(1, 64, 2):                       # unit z: 1+3z^2 = 4 w, w odd
        w = (1 + 3 * z * z) // 4 % 16               # P = m^4 w/3, and 1/3 = 11 Q_2^{*4}
        cls = (11 * w) % 16
        assert (cls == 11) == (z % 32 in (1, 31)) and (cls == 9) == (z % 32 in (11, 21))
    for k in range(1, 12):                          # z = 2^-k zeta: 1+3z^2 = 4^-k (3 zeta^2 + 4^k)
        for zeta in range(1, 64, 2):
            w = (3 * zeta * zeta + 4 ** k) % 16     # odd unit; P = m^4 4^-k w/12
            v = (-2 * k - 2) % 4
            cls = (v, (11 * w) % 16)                # 1/12 = 2^-2 * 11 in Q_2^*/Q_2^{*4}
            assert (cls == (0, 9)) == (k % 2 == 1 and k >= 3 and zeta % 8 in (3, 5))
            assert cls != (0, 11)
    # z with positive valuation: 1+3z^2 is a unit, v(P) = -2 = 2 mod 4: neither class.
    if '--lean' not in sys.argv:
        print('slope criterion residue table verified')


def cross_to_marks(x):
    x00, x01, x02, x10, x20 = x
    return [x00 ** 3, x10 ** 3, x20 ** 3], [x00 ** 3 - t ** 3 for t in (x00, x01, x02)]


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
    """Lift marks mod 2^radius to marks with 0 < y increasing along rows and columns."""
    B = 1 << radius
    return ([ri % B + (100 + 10 * i) * B for i, ri in enumerate(r)],
            [cj % B + (50 - 3 * j) * B for j, cj in enumerate(c)])


BASES = {
    'empty': [945253, -183135, 634209, 806009, -35515547],
    'block': [-44740140, 48672959, -24077441, 53487568, 234002128],
    'two lines': [13431296, -21757472, -15826944, 18103239, -7002311],
    'all but one': [468113555456, -1050653852007, -302316271360, 294148149248, -34190302128],
}


def main():
    out = print if '--lean' not in sys.argv else (lambda *a, **k: None)
    slope_table()
    targets = target_patterns()
    found = {}
    for name, x in BASES.items():
        r, c = cross_to_marks(x)
        cl, radius = classes(r, c)
        assert all(t in (9, 27) for row in cl for t in row), (name, cl)
        out(f'base {name}: classes {cl}, constant on marks + 2^{radius} Z_2^6')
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
    out(f'all {len(found)} labelled 3-adic patterns have positive 2-adic controls')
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
                k3 = v2(y)
                k[i, j], u[i, j] = k3 // 3, y >> k3
                w[i, j] = pow(u[i, j] % (1 << K), pow(3, -1, 1 << (K - 2)), 1 << K) % (1 << Kp)
                assert (w[i, j] ** 3 - u[i, j]) % (1 << Kp) == 0 and w[i, j] % 2 == 1
        a = {ij: (1 << k[ij]) * w[ij] for ij in k}
        v, o, e, q, D = {}, {}, {}, {}, {}
        for R, (i, kk) in enumerate(PAIRS):
            for C, (j, l) in enumerate(PAIRS):
                ed = [a[i, l] - a[i, j], a[kk, l] - a[kk, j], a[kk, j] - a[i, j], a[kk, l] - a[i, l]]
                P = 1
                for t, d in enumerate(ed):
                    if d == 0:
                        return None
                    v[R, C, t] = v2(d)
                    o[R, C, t] = d >> v2(d)
                    if v[R, C, t] + 4 > Kp:
                        return None
                    P *= d
                D[R, C] = cl[R][C]
                X = D[R, C] ** 3 * P
                e[R, C] = v2(X) // 4
                assert v2(X) % 4 == 0 and (X >> v2(X)) % 16 == 1
                q[R, C] = ((X >> (4 * e[R, C])) - 1) // 16
        return k, u, w, v, o, D, e, q

    Kp = 5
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
    out = ['def controls : List Control := [']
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
    out.append(',\n'.join(items))
    out.append(']')
    return '\n'.join(out)


if __name__ == '__main__':
    found = main()
    if '--lean' in sys.argv:
        print(lean_block(found))
