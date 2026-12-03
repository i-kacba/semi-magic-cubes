"""Base-point configurations of a twisted cubic grid (Singular certificate).

A rectangle (i,k; j,l) is a base-point rectangle if its four binary cubics share a root z.
At a real point z the vanishing cells form blocks R x C (rows with a_i = v, columns with b_j = -v);
the 2x2 rectangles inside a block with |R|,|C| >= 2 are exactly the base-point rectangles at z.
This script
  1. enumerates all block configurations in which every row pair and column pair carries
     1 or 3 base-point rectangles, blocks cover disjoint rectangles and no cell lies in
     more than three blocks (five classes up to row/column permutations and transposition);
  2. for each class writes the linear conditions
        * the cells of a block vanish at its point,
        * for a block (R, C) at z, a row m outside R and columns j, l in C:  f_mj - f_ml ∝ l_z^3,
          and symmetrically for a column outside C,
     with the first three points at (1:0), (0:1), (1:1) and further points (1:tau_k);
  3. adds the coefficients of the four basic rectangle nonics (expanded with sympy),
  4. lets Singular compute the minimal associated primes (after saturating tau_k(tau_k-1) and
     tau_k - tau_l) and reports, for each prime, whether all 4x4 minors of the 9x4 coefficient
     matrix lie in it (span <= 3) and whether some pair of forms is proportional.
Controls: a known real 3-by-2 grid with one base-point block satisfies the generated equations,
and the span test reports span 4 for the permutation configuration without its cube relations.

Run: SINGULAR=/path/to/Singular python3 -B twisted_cubic_base_points.py
"""
import itertools, os, subprocess, tempfile
import sympy as sp

SING = os.environ.get('SINGULAR', 'Singular')
PAIRS = [(0, 1), (0, 2), (1, 2)]
S_, T_ = sp.symbols('S T')


def enumerate_configs():
    blocks = [(rp, cp) for rp in PAIRS for cp in PAIRS] + [(rp, (0, 1, 2)) for rp in PAIRS] + [((0, 1, 2), cp) for cp in PAIRS]
    rects = lambda b: {(r, c) for r in itertools.combinations(b[0], 2) for c in itertools.combinations(b[1], 2)}
    found = set()
    for k in range(1, 10):
        for S in itertools.combinations(blocks, k):
            cov = [rects(b) for b in S]
            U = set().union(*cov)
            if sum(map(len, cov)) != len(U):
                continue
            if any(sum(r[0] == p for r in U) not in (1, 3) for p in PAIRS) or any(sum(r[1] == p for r in U) not in (1, 3) for p in PAIRS):
                continue
            if max(sum(i in R and j in C for R, C in S) for i in range(3) for j in range(3)) > 3:
                continue
            best = None
            for pr in itertools.permutations(range(3)):
                for pc in itertools.permutations(range(3)):
                    for tr in (False, True):
                        img = []
                        for R, C in S:
                            R2, C2 = tuple(sorted(pr[r] for r in R)), tuple(sorted(pc[c] for c in C))
                            img.append((C2, R2) if tr else (R2, C2))
                        key = tuple(sorted(img))
                        best = key if best is None or key < best else best
            found.add(best)
    return sorted(found, key=lambda s: (len(s), s))


def point(k, taus):
    if k == 0: return [1, 0, 0, 0], [0, 0, 0, 1]
    if k == 1: return [0, 0, 0, 1], [1, 0, 0, 0]
    if k == 2: return [1, 1, 1, 1], [1, -3, 3, -1]
    t = taus[k]
    return [1, t, t**2, t**3], [t**3, -3*t**2, 3*t, -1]


def linear_conditions(blocks, coef, taus, nrows, ncols):
    eqs = []
    def prop(diff, vec):
        for a, b in itertools.combinations(range(4), 2):
            eqs.append(sp.expand(diff[a]*vec[b] - diff[b]*vec[a]))
    for k, (R, C) in enumerate(blocks):
        van, cub = point(k, taus)
        for i in R:
            for j in C:
                eqs.append(sp.expand(sum(van[e]*coef[i][j][e] for e in range(4))))
        for m in [r for r in range(nrows) if r not in R]:
            for j, l in itertools.combinations(C, 2):
                prop([coef[m][j][e] - coef[m][l][e] for e in range(4)], cub)
        for n in [c for c in range(ncols) if c not in C]:
            for i, kk in itertools.combinations(R, 2):
                prop([coef[i][n][e] - coef[kk][n][e] for e in range(4)], cub)
    return eqs


def cube_conditions(coef, rects):
    F = [[sum(coef[i][j][e]*S_**(3-e)*T_**e for e in range(4)) for j in range(len(coef[0]))] for i in range(len(coef))]
    eqs = []
    for (i, k), (j, l) in rects:
        G = sp.Poly(sp.expand(F[i][j]**3 - F[i][l]**3 - F[k][j]**3 + F[k][l]**3), S_, T_)
        eqs += [sp.expand(c) for c in G.coeffs()]
    return eqs


def singular(name, variables, eqs, coefmat, taus):
    tv = list(taus.values())
    h = sp.Mul(*tv, *[t - 1 for t in tv], *[a - b for a, b in itertools.combinations(tv, 2)])
    nr = len(coefmat)
    s = ['LIB "elim.lib"; LIB "primdec.lib"; LIB "matrix.lib";',
         f'ring r = 0, ({",".join(map(str, variables))}), dp;',
         'ideal I = ' + (',\n'.join(str(e).replace('**', '^') for e in eqs if e != 0) or '0') + ';',
         f'poly h = {str(h).replace("**", "^")};',
         'if (h != 1) { def SS = sat(I, h); if (typeof(SS) == "list") { I = SS[1]; } else { I = SS; } }',
         'I = std(I);',
         f'print("{name}: dim " + string(dim(I)));',
         f'matrix A[{nr}][4] = ' + ','.join(str(v).replace('**', '^') for row in coefmat for v in row) + ';',
         'ideal M4 = minor(A, 4);',
         'if (dim(I) >= 0) { list L = minAssGTZ(I); int k; int z; int span4; int prop2; int a; int b;',
         '  for (k = 1; k <= size(L); k++) { ideal P = std(L[k]); span4 = 0;',
         '    for (z = 1; z <= size(M4); z++) { if (reduce(M4[z], P) != 0) { span4 = 1; } }',
         f'    prop2 = 0; for (a = 1; a <= {nr}; a++) {{ for (b = a + 1; b <= {nr}; b++) {{',
         '      matrix B2[2][4] = A[a,1..4], A[b,1..4]; ideal m2 = minor(B2, 2); if (size(reduce(m2, P)) == 0) { prop2 = 1; } kill B2; kill m2; } }',
         '    print("  prime " + string(k) + ": dim " + string(dim(P)) + ", span4 " + string(span4) + ", proportional pair " + string(prop2)); kill P; } }',
         'quit;']
    with tempfile.NamedTemporaryFile('w', suffix='.sing', delete=False) as f:
        f.write('\n'.join(s) + '\n')
        path = f.name
    out = subprocess.run([SING, '-q', path], capture_output=True, text=True, timeout=7200).stdout
    os.unlink(path)
    return '\n'.join(l for l in out.splitlines() if 'redefining' not in l)


def run_grid(name, blocks, nrows, ncols, rects, normalize=()):
    coef = [[[sp.Symbol(f'c{i}{j}{e}') for e in range(4)] for j in range(ncols)] for i in range(nrows)]
    flat = [v for row in coef for f in row for v in f]
    taus = {k: sp.Symbol(f'tau{k}') for k in range(3, len(blocks))}
    lin = linear_conditions(blocks, coef, taus, nrows, ncols) + list(normalize)
    if not taus:
        # solve the linear part exactly and pass reduced variables to Singular
        M = sp.Matrix([[sp.diff(e, v) for v in flat] for e in lin])
        rhs = sp.Matrix([-e.subs({v: 0 for v in flat}) for e in lin])
        sol, params = M.gauss_jordan_solve(rhs)
        lam = list(params)
        sub = dict(zip(flat, list(sol)))
        coefmat = [[sp.expand(sub[v]) for v in f] for row in coef for f in row]
        cube = cube_conditions([[[sub[v] for v in f] for f in row] for row in coef], rects)
        return singular(name, lam, cube, coefmat, taus)
    cube = cube_conditions(coef, rects)
    coefmat = [list(f) for row in coef for f in row]
    return singular(name, flat + list(taus.values()), lin + cube, coefmat, taus)


RECTS33 = [((0, 1), (0, 1)), ((0, 1), (1, 2)), ((1, 2), (0, 1)), ((1, 2), (1, 2))]
configs = enumerate_configs()
print(f'{len(configs)} block configurations up to symmetry')
for n, blocks in enumerate(configs):
    print(f'configuration {n}: blocks {blocks}', flush=True)
    print(run_grid(f'config {n}', list(blocks), 3, 3, RECTS33), flush=True)

# Controls.
# (a) The encoders: the real 3-by-2 grid with one base-point block found from the square system
#     (roots i, -2/sqrt7 + i, -1/sqrt7 + 2i, block at (0:1) in the affine chart) is moved to (1:0)
#     by s <-> t; its forms must satisfy linear_conditions and cube_conditions to working precision.
import mpmath as mp
mp.mp.dps = 50
SQ3 = mp.sqrt(3)
Wb = {1: mp.mpc(0, 1), 2: mp.mpc(-2 / mp.sqrt(7), 1), 3: mp.mpc(-1 / mp.sqrt(7), 2)}
pick = lambda n, sgn: Wb[n] if sgn == 0 else mp.conj(Wb[n])
def pfr(rs):
    q = [mp.mpc(1)]
    for r in rs:
        q2 = [mp.mpc(0)] * (len(q) + 1)
        for i, cc in enumerate(q):
            q2[i] += -r * cc
            q2[i + 1] += cc
        q = q2
    return q
def cubepoly(f):
    out = [mp.mpf(0)] * 10
    for i in range(4):
        for j in range(4):
            for k in range(4):
                out[i + j + k] += f[i] * f[j] * f[k]
    return out
rowsb = []
for a, others, sg in ((1, (2, 3), (0, 1)), (2, (1, 3), (0, 1))):
    F1 = pfr([pick(n, si) for n, si in zip(others, sg)])
    F0 = pfr([Wb[a], mp.conj(Wb[a])])
    A = mp.matrix([[mp.re(F1[i]), mp.im(F1[i])] for i in range(3)])
    al, be = mp.lu_solve(A.T * A, A.T * mp.matrix([mp.re(cc) for cc in F0]))
    G = [mp.mpc(be, al) * cc for cc in F1] + [0]
    rowsb.append(([mp.re(cc) + SQ3 * mp.im(cc) for cc in G], [mp.re(cc) - SQ3 * mp.im(cc) for cc in G]))
F1 = pfr([pick(1, 0), pick(2, 0), pick(3, 1)])
rowsb.append(([mp.re(cc) + SQ3 * mp.im(cc) for cc in F1], [mp.re(cc) - SQ3 * mp.im(cc) for cc in F1]))
Dm = [[a - b for a, b in zip(cubepoly(x), cubepoly(y))] for x, y in rowsb]
ratios = [Dm[0][6] / d[6] for d in Dm]
scale = [mp.sign(q) * abs(q) ** (mp.mpf(1) / 3) for q in ratios]
rowsb = [([sc * v for v in x], [sc * v for v in y]) for sc, (x, y) in zip(scale, rowsb)]
vals = {}
for i in range(3):
    for j in range(2):
        cs = list(reversed(rowsb[i][j]))   # s <-> t moves (0:1) to (1:0)
        for e in range(4):
            vals[sp.Symbol(f'c{i}{j}{e}')] = sp.Float(str(cs[e]), 50)
coefc = [[[sp.Symbol(f'c{i}{j}{e}') for e in range(4)] for j in range(2)] for i in range(3)]
lin = linear_conditions([((0, 1), (0, 1))], coefc, {}, 3, 2)
cub = cube_conditions(coefc, [((0, 1), (0, 1)), ((1, 2), (0, 1))])
Mv = sp.Matrix([[vals[coefc[i][j][e]] for e in range(4)] for i in range(3) for j in range(2)])
print('control (a): max |linear| =', sp.N(max(abs(e.subs(vals)) for e in lin), 5),
      ', max |cube| =', sp.N(max(abs(e.subs(vals)) for e in cub), 5),
      ', smallest singular value of the 6x4 coefficient matrix =',
      mp.nstr(min(mp.svd_r(mp.matrix([[mp.mpf(str(v)) for v in Mv.row(r)] for r in range(6)]), compute_uv=False)), 5), flush=True)
# (b) The span test: the permutation configuration without the cube relations has generic span 4.
perm = [b for b in configs if len(b) == 3 and all(len(R) == 2 and len(C) == 2 for R, C in b)][0]
print('control (b), permutation configuration without cube relations:')
print(run_grid('control (b)', list(perm), 3, 3, []), flush=True)
