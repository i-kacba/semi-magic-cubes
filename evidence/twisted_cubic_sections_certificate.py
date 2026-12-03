"""Interval certificate that the squarefree 3x2 configuration has no third column.

Rows 0 and 1 of the configuration (pattern 131, x > 0) are written exactly over K = Q(theta),
theta = x + sqrt3, x^4 - x^2 - 3 = 0; the identity D_0 = k1 D_1 of the row nonics is checked exactly.
For each of the four sign choices of rows 0 and 1 (row negation (x, y) -> (-y, -x)) the nonic
Delta = X_0^3 - k1 X_1^3 is evaluated with interval arithmetic (mpmath.iv, outward rounding).
Each approximate root becomes an exact singleton centre c (taken on the real axis for the real
root), and the disk |w - c| <= R with R the interval upper bound of 9 |Delta(c)| / |Delta'(c)|
contains a root. Interval tests certify that the nine disks are pairwise disjoint, that one is
centred on the real axis (closed under conjugation, so its unique root is real) and that four lie
strictly above and four strictly below the real axis. Boxes c + [-1,1] R are formed in interval
arithmetic. A real solution (X, Y) of
X^3 - Y^3 = Delta with binary cubics is determined by the roots of X - Y (the real root and one
conjugate pair) and the roots of X - zeta Y (one root of each remaining pair), and it needs the
three cubics with these roots to have rank two. For each of the 32 splittings the script encloses
the 3x3 minors of [F0; Re F1; Im F1]; a minor whose interval excludes 0 rejects the splitting.
If 28 splittings are rejected, the four known real sections (the two columns and their images
(-Y, -X)) are all real sections.

Run: python3 -B twisted_cubic_sections_certificate.py   (needs sympy, mpmath)
"""
import itertools
import sys
import sympy as sp
import mpmath as mp
from mpmath import iv

mp.mp.dps = 80
iv.dps = 80
x, r3, t = sp.symbols('x r3 t', real=True)
th = sp.Symbol('th')
mth = th**8 - 14*th**6 + 55*th**4 - 198*th**2 + 9


def red(e):
    e = sp.rem(sp.Poly(sp.expand(e), x), sp.Poly(x**4 - x**2 - 3, x)).as_expr()
    return sp.expand(sp.rem(sp.Poly(sp.expand(e), r3), sp.Poly(r3**2 - 3, r3)).as_expr())


basis = [x**i * r3**j for i in range(4) for j in range(2)]
Minv = sp.Matrix([[sp.Poly(red((x + r3)**k), x, r3).coeff_monomial(b) for b in basis] for k in range(8)]).inv()


def to_theta(e):
    v = sp.Matrix([[sp.Poly(red(e), x, r3).coeff_monomial(b) for b in basis]]) * Minv
    return sp.expand(sum(v[k] * th**k for k in range(8)))


def tred(a): return sp.rem(sp.Poly(sp.expand(a), th), sp.Poly(mth, th)).as_expr()
def tinv(a): return sp.invert(sp.Poly(a, th), sp.Poly(mth, th)).as_expr()


def pmul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return [tred(o) for o in out]


def cube(p): return pmul(pmul(p, p), p)
def sub(p, q):
    n = max(len(p), len(q))
    return [sp.expand(a - b) for a, b in zip(p + [0] * (n - len(p)), q + [0] * (n - len(q)))]


s13 = 2 * x**2 - 1
W = [sp.I, x + sp.I * (5 + s13) / 6, 2 * x + sp.I, x + sp.I * (1 + s13) / 6]
pat = (1, 3, 1)
J = sp.Symbol('J')
rows = []
for m in range(2):
    T1 = [sp.conjugate(W[n]) if n == pat[m] else W[n] for n in range(4) if n != m]
    T1 = [sp.re(u) + J * sp.im(u) for u in map(sp.expand, T1)]
    F = sp.rem(sp.Poly(sp.expand(sp.Mul(*[(t - u) for u in T1])), J), sp.Poly(J**2 + 1, J))
    ReF, ImF = sp.expand(F.coeff_monomial(1)), sp.expand(F.coeff_monomial(J))
    rows.append(tuple([to_theta(c) for c in sp.Poly(sp.expand(ReF + s * r3 * ImF), t).all_coeffs()[::-1]] for s in (1, -1)))
D0 = sub(cube(rows[0][0]), cube(rows[0][1]))
D1 = sub(cube(rows[1][0]), cube(rows[1][1]))
k = next(i for i in range(len(D1)) if D1[i] != 0)
k1 = tred(D0[k] * tinv(D1[k]))
assert all(tred(k1 * b - a) == 0 for a, b in zip(D0, D1)), 'row nonics not proportional'
print('exact: D_0 = k1 D_1 over Q(theta)')

TH = iv.sqrt((1 + iv.sqrt(13)) / 2) + iv.sqrt(3)
THm = mp.sqrt((1 + mp.sqrt(13)) / 2) + mp.sqrt(3)


def ival(e, at):
    P = sp.Poly(e, th)
    return sum((iv.mpf(int(sp.fraction(c)[0])) / iv.mpf(int(sp.fraction(c)[1]))) * at**m[0] for m, c in zip(P.monoms(), P.coeffs())) if e != 0 else iv.mpf(0)


def mval(e):
    P = sp.Poly(e, th)
    return sum(mp.mpf(int(sp.fraction(c)[0])) / int(sp.fraction(c)[1]) * THm**m[0] for m, c in zip(P.monoms(), P.coeffs())) if e != 0 else mp.mpf(0)


def ipoly(coefs, z):
    acc = iv.mpc(0)
    for c in reversed(coefs):
        acc = acc * z + c
    return acc


U = iv.mpf([-1, 1])


def iabs(z):
    return iv.sqrt(z.real**2 + z.imag**2)


def iprod(roots):
    p = [iv.mpc(1)]
    for r in roots:
        q = [iv.mpc(0)] * (len(p) + 1)
        for i, c in enumerate(p):
            q[i] += -r * c
            q[i + 1] += c
        p = q
    return p


def idet3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def certify(flips):
    X = [rows[i][0] if f == 0 else [sp.expand(-c) for c in rows[i][1]] for i, f in enumerate(flips)]
    Delta = sub(cube(X[0]), [tred(k1 * c) for c in cube(X[1])])
    assert len(Delta) == 10
    icoef = [iv.mpc(ival(c, TH)) for c in Delta]
    dcoef = [icoef[i] * i for i in range(1, 10)]
    assert icoef[9].real.a > 0 or icoef[9].real.b < 0, 'leading coefficient not certified nonzero'
    approx = mp.polyroots([mval(c) for c in Delta][::-1], maxsteps=500, extraprec=500)
    disks = []   # (centre re, centre im) as exact singleton intervals, radius R as a singleton upper bound
    for z in approx:
        cre = iv.mpf(mp.re(z))                                        # exact: same precision as mp
        cim = iv.mpf(0) if abs(mp.im(z)) < mp.mpf(10)**-40 else iv.mpf(mp.im(z))
        c = iv.mpc(cre, cim)
        pz, dz = ipoly(icoef, c), ipoly(dcoef, c)
        dabs = iabs(dz)
        assert dabs.a > 0, 'derivative not certified nonzero'
        R = iv.mpf((9 * iabs(pz) / dabs).b)                           # each disk |w - c| <= R contains a root
        disks.append((cre, cim, R))
    margin = mp.inf
    for (ar, ai, aR), (br, bi, bR) in itertools.combinations(disks, 2):
        gap = iv.sqrt((ar - br)**2 + (ai - bi)**2) - (aR + bR)
        assert gap.a > 0, 'root disks not certified disjoint'
        margin = min(margin, mp.mpf(gap.a))
    # nine disjoint disks, each with a root, and degree 9: exactly one root per disk
    real = [d for d in disks if d[1].a == 0 and d[1].b == 0]
    upper = [d for d in disks if (d[1] - d[2]).a > 0]
    lower = [d for d in disks if (d[1] + d[2]).b < 0]
    # a disk centred on the real axis is closed under conjugation, so its unique root is real
    assert len(real) == 1 and len(upper) == 4 and len(lower) == 4, 'root classification not certified'
    rr, _, rR = real[0]
    rho = iv.mpc(rr + U * rR, 0)
    boxes = [iv.mpc(cr + U * R, ci + U * R) for cr, ci, R in upper]   # roots in the upper half-plane
    conj = lambda b: iv.mpc(b.real, -b.imag)
    rejected, smallest = 0, mp.inf
    for P0 in range(4):
        F0 = [c.real for c in iprod([rho, boxes[P0], conj(boxes[P0])])]
        rest = [i for i in range(4) if i != P0]
        for signs in itertools.product((0, 1), repeat=3):
            F1 = iprod([boxes[i] if sg == 0 else conj(boxes[i]) for i, sg in zip(rest, signs)])
            M = [F0, [c.real for c in F1], [c.imag for c in F1]]
            for cols in itertools.combinations(range(4), 3):
                d = idet3([[M[a][c] for c in cols] for a in range(3)])
                if d.a > 0 or d.b < 0:
                    rejected += 1
                    smallest = min(smallest, mp.mpf(d.a) if d.a > 0 else -mp.mpf(d.b))
                    break
    rmax = max(mp.mpf(R.b) for _, _, R in disks)
    print(f'flips {flips}: radius bound {mp.nstr(rmax, 3)}, disk gap >= {mp.nstr(margin, 3)}, '
          f'splittings rejected {rejected} of 32, smallest certified |minor| {mp.nstr(smallest, 3)}', flush=True)
    return rejected == 28


results = [certify(f) for f in itertools.product((0, 1), repeat=2)]
if not all(results):
    print('certificate INCOMPLETE')
    sys.exit(1)
print('certificate complete: in every case the four known real sections are the only real sections')
