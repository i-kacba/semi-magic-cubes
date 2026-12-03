"""3-adic controls for the 25 labelled class patterns of edge_product_three_adic.md.

For each labelled pattern, the marks come from `binary_marks` of edge_product_three_adic.py
(one binary tree per pattern, no new enumeration). Cells r[i] - c[j] are positive, distinct and
increasing along rows and columns. Each cell is 27^k u with u = +-1 mod 9, so it has a unique
cube root in Z_3, approximated by 3^k w with w^3 = u mod 3^K. Hensel at 3 loses one digit, so
the true root agrees with 3^k w mod 3^(K-1). Every edge of an approximate rectangle is 3^v o
with o prime to 3 and v + 2 <= K; the edge product then lies in 9 Z_3^{*4} or 27 Z_3^{*4}
exactly when sum v = 2 or 3 mod 4 and prod o = 1 mod 3.

Run: python3 -B edge_product_three_controls.py          (checks the 25 controls)
     python3 -B edge_product_three_controls.py --lean   (prints the certificate block of
                                                          EdgeProductThreeControls.lean)
"""
import sys

import edge_product_three_adic as T

PAIRS = [(0, 1), (0, 2), (1, 2)]


def v3(n):
    assert n != 0
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def marks_by_pattern():
    """One (r, c) per labelled pattern, as in the realisation check of the tree script."""
    found = {}
    for tree in T.trees(frozenset(range(6))):
        nodes, pattern, equations = T.constraints(tree)
        if len(nodes) != 5 or pattern in found:
            continue
        parity = next((s for s in range(1 << len(nodes))
                       if all((mask & s).bit_count() % 2 == bit for mask, bit in equations)), None)
        if parity is None:
            continue
        m = T.binary_marks(nodes, parity)
        found[pattern] = (m[:3], m[3:])
    assert set(found) == T.expected_patterns()
    return found


def certificate(r, c, pattern):
    y = [[ri - cj for cj in c] for ri in r]
    assert all(0 < y[i][j] < y[i][j + 1] for i in range(3) for j in range(2))
    assert all(y[i][j] < y[i + 1][j] for i in range(2) for j in range(3))
    assert len({t for row in y for t in row}) == 9
    k = [[v3(t) // 3 for t in row] for row in y]
    assert all(v3(y[i][j]) == 3 * k[i][j] for i in range(3) for j in range(3))
    u = [[y[i][j] // 27 ** k[i][j] for j in range(3)] for i in range(3)]
    big = 80
    wbig = [[T.root_mod_power(u[i][j], big) for j in range(3)] for i in range(3)]
    approx = lambda W: [[3 ** k[i][j] * W[i][j] for j in range(3)] for i in range(3)]

    def edges(a, R, C):
        (i, kk), (j, l) = PAIRS[R], PAIRS[C]
        return [a[i][l] - a[i][j], a[kk][l] - a[kk][j], a[kk][j] - a[i][j], a[kk][l] - a[i][l]]

    maxv = max(v3(d) for R in range(3) for C in range(3) for d in edges(approx(wbig), R, C))
    K = max(3, maxv + 2)
    w = [[wbig[i][j] % 3 ** K for j in range(3)] for i in range(3)]
    assert all((w[i][j] ** 3 - u[i][j]) % 3 ** K == 0 and w[i][j] % 3 for i in range(3) for j in range(3))
    a = approx(w)
    v, o, D, e = {}, {}, {}, {}
    for R in range(3):
        for C in range(3):
            ed = edges(a, R, C)
            vs = [v3(d) for d in ed]
            assert all(x + 2 <= K for x in vs)
            os_ = [d // 3 ** x for d, x in zip(ed, vs)]
            prod = os_[0] * os_[1] * os_[2] * os_[3]
            assert prod % 3 == 1, 'unit part is not a fourth power'
            s = sum(vs)
            assert s % 4 in (2, 3)
            D[R, C] = 27 if s % 4 == 3 else 9
            assert (D[R, C] == 27) == bool(pattern[3 * R + C])
            e[R, C] = (s - s % 4) // 4
            v[R, C], o[R, C] = vs, os_
    return dict(r=r, c=c, K=K, k=k, u=u, w=w, v=v, o=o, D=D, e=e)


def lean(cert, label):
    m3 = lambda f: '![' + ', '.join('![' + ', '.join(str(f(i, j)) for j in range(3)) + ']'
                                   for i in range(3)) + ']'
    m34 = lambda f: m3(lambda i, j: '![' + ', '.join(str(x) for x in f(i, j)) + ']')
    k, u, w = cert['k'], cert['u'], cert['w']
    return (f'  -- {label}\n'
            f'  {{ r := ![{", ".join(map(str, cert["r"]))}], c := ![{", ".join(map(str, cert["c"]))}],\n'
            f'    K := {cert["K"]}, k := {m3(lambda i, j: k[i][j])},\n'
            f'    u := {m3(lambda i, j: u[i][j])},\n'
            f'    w := {m3(lambda i, j: w[i][j])},\n'
            f'    v := {m34(lambda R, C: cert["v"][R, C])},\n'
            f'    o := {m34(lambda R, C: cert["o"][R, C])},\n'
            f'    D := {m3(lambda R, C: cert["D"][R, C])}, e := {m3(lambda R, C: cert["e"][R, C])} }}')


def label_of(p):
    n = sum(p)
    return {0: 'empty', 4: 'block', 6: 'two lines', 8: 'all but one'}[n] + ' ' + ''.join(map(str, p))


def main():
    found = marks_by_pattern()
    certs = []
    for p in sorted(found, key=lambda p: (sum(p), p)):
        r, c = found[p]
        certs.append((label_of(p), certificate(r, c, p)))
    if '--lean' in sys.argv:
        print('def controls : List Control := [')
        print(',\n'.join(lean(cert, label) for label, cert in certs))
        print(']')
    else:
        for label, cert in certs:
            print(f'{label}: K = {cert["K"]}, marks below 3^{max(abs(x) for x in cert["r"] + cert["c"]).bit_length() * 0.6309:.0f}')
        print(f'all {len(certs)} labelled patterns realised by positive increasing 3-adic controls')


if __name__ == '__main__':
    main()
