"""Exact reconstruction, compatibility, and rational control checks."""
from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "foundations"))
from check import grids, zcube  # run this script as __main__

IJ = list(combinations(range(3), 2))
PERMS = list(permutations(range(3)))
SEEDS = (HERE.parents[2] / "2026-11-29-read-https-lefttosolve-com-p-ca2093da"
         / "open-math-agents/.oma/semi-magic-cubes/seeds-20000.txt")


def lam(a):
    x, y, z = a
    return (x + y - z)**2 - 4*x*y


def triple(M, p):
    return tuple(M[i][p[j]] * M[j][p[i]] for i, j in IJ)


def semi(M):
    return tuple(tuple(M[(1+r+2*s) % 3][(r+s) % 3] for s in range(3)) for r in range(3))


def lines(R):
    cols = list(zip(*R))
    return [tuple(x*y for x, y in zip(A[i], A[j]))
            for A in (R, cols) for i, j in IJ]


def e_values(A, B):
    t = [a+b for a, b in zip(A, B)]
    return tuple((t[j]+t[k]-t[i])/2 for i, (j, k) in enumerate(reversed(IJ)))


def inverse(A, B):
    A, B = tuple(map(Q, A)), tuple(map(Q, B))
    e = e_values(A, B)
    assert sum(i*(a-b) for i, a, b in zip(e, A, B)) == 0
    return (tuple(e[j]*e[k] for j, k in reversed(IJ)),
            tuple(i*a for i, a in zip(e, A)), tuple(i*b for i, b in zip(e, B)))


def root(x):
    x = Q(x)
    a, b = zcube(x.numerator), zcube(x.denominator)
    return None if a is None or b is None else Q(a, b)


def primitive(R):
    L = lcm(*(Q(x).denominator for row in R for x in row))
    R = tuple(tuple(int(x*L) for x in row) for row in R)
    G = gcd(*(x for row in R for x in row))
    return tuple(tuple(x//G for x in row) for row in R)


def verify_edges(ordered):
    """Three ordered row-pair triples, then three ordered column-pair triples."""
    assert len(ordered) == 6 and all(min(row) > 0 for row in ordered)
    uv = {ij: tuple(map(Q, row)) for ij, row in zip(IJ, ordered[:3])}
    vh = {jk: tuple(map(Q, row)) for jk, row in zip(IJ, ordered[3:])}
    for i, l in IJ:
        for j, k in IJ:
            if uv[i, l][j]*uv[i, l][k] != vh[j, k][i]*vh[j, k][l]:
                return None
    square = prod(vh[j, k][0] for j, k in IJ)
    a, b = isqrt(square.numerator), isqrt(square.denominator)
    if a*a != square.numerator or b*b != square.denominator:
        return None
    r00 = Q(a, b)/vh[1, 2][0]
    row0 = (r00, vh[0, 1][0]/r00, vh[0, 2][0]/r00)
    R = (row0, tuple(x/y for x, y in zip(uv[0, 1], row0)),
         tuple(x/y for x, y in zip(uv[0, 2], row0)))
    assert lines(R) == list(ordered)
    return R


def adjacent(M):
    m, X, Y = M[0]
    Z, u, v = M[1]
    W, r, s = M[2]
    A, B, C = triple(M, (0, 1, 2))
    Bp, Ap, Cp = triple(M, (0, 2, 1))
    assert (Ap, Bp, Cp) == (X*W, Y*Z, u*s)
    assert A*B == Ap*Bp and A+B-C == Ap+Bp-Cp
    alpha, beta, gamma = Q(Ap, A), Q(Bp, A), Q(C, A)
    L, t, f = Q(Z, X), Q(v, X), Q(m, X)
    assert (1-alpha)*L+beta-1 == Q(v-r, X)
    assert (t*(t+1-beta)) == ((1-alpha)*t+gamma)*L
    assert f == L+beta-t
    assert Q(Cp, A) == gamma+(1-alpha)*(beta-1)
    assert (1-alpha*beta-gamma)**2-4*alpha*beta*gamma == Q(lam((A,B,C)), A*A)
    return alpha, beta, gamma, L, t


def controls():
    counts = Counter()
    for P, T in grids(SEEDS, 400):
        M = tuple(tuple(p-q for q in T) for p in P)
        D = lam(triple(M, (0, 1, 2)))
        assert all(lam(triple(M, p)) == D for p in PERMS)
        assert len({tuple(sorted(triple(M, p))) for p in PERMS}) == 6
        rational = [p for p in PERMS if all(root(x) is not None for x in triple(M, p))]
        assert len(rational) == 2 and list(set(zip(range(3), rational[0]))
                                          & set(zip(range(3), rational[1]))) == [(2, 2)]
        # Relabel rows and columns to put the missing cell at (0,0).
        rows = (2, 0, 1)
        cols = tuple(rational[0][i] for i in rows)
        N = tuple(tuple(M[i][j] for j in cols) for i in rows)
        alpha, beta, gamma, L, t = adjacent(N)
        z, s = root(L), root(t)
        assert z is not None and s is not None
        assert (z/s)**3 == (s**3+1-beta)/((1-alpha)*s**3+gamma)
        assert root(s**3+1-beta) is not None
        assert root(L+beta-s**3) is None
        assert alpha != 1 and beta != 1 and gamma+(1-alpha)*(beta-1) != 0
        counts["adjacent genus-10 points missing the pivot cube"] += 1
        R = semi(M)
        for grid in (R, tuple(zip(*R))):
            for i, j in IJ:
                remaining = next(k for k in range(3) if k not in (i, j))
                ordered = (grid[remaining], grid[i], grid[j])
                dims = lines(ordered)
                result = inverse(*dims[:2])
                assert result == tuple(tuple(x*prod(ordered[0]) for x in row)
                                       for row in ordered)
                assert lam(dims[0]) == lam(dims[1]) == D
                assert not all(root(x) is not None for x in e_values(
                    tuple(map(Q, dims[0])), tuple(map(Q, dims[1])))) or not all(
                        root(x) is not None for y in dims[:2] for x in y)
                assert verify_edges(dims) == ordered
                counts["disjoint inverses"] += 1
        counts["grids"] += 1
    assert counts["grids"] == 400
    print(dict(counts))


def read_shapes(path):
    out = defaultdict(list)
    for line in Path(path).read_text().splitlines():
        bits = line.split()
        if bits[0] == "shape":
            d, a, b, c, D = map(int, bits[1:])
            assert D == lam((a**3, b**3, c**3)) and D % d == 0
            scale = isqrt(zcube(D//d))
            assert scale**6 * d == D
            out[d].append((Q(a, scale), Q(b, scale), Q(c, scale)))
    return out


def read_local_D():
    reports = HERE.parent / "ranksieve"
    target = {8, 64, 9, 27, 243, 729, 7, 13, 19, 37}
    out = {}
    for filename in ("small.txt", "three-six.txt", "split.txt"):
        for line in (reports / filename).read_text().splitlines():
            if line and line[0].isdigit():
                modulus = int(line.split(":", 1)[0])
            elif modulus in target and line.startswith(" D "):
                row = line.strip()[2:]
                if row.startswith("except "):
                    out[modulus] = set(range(modulus)) - set(literal_eval(row[7:]))
                else:
                    out[modulus] = set(literal_eval(row))
    assert set(out) == target
    return out


def local_D(D, allowed):
    return all(D % m in residues for m, residues in allowed.items())


def compatible(path):
    allowed = read_local_D()
    for d, group in sorted(read_shapes(path).items()):
        # Smaller classes are illustrative controls, not full search candidates.
        counts = Counter(dict.fromkeys(("orders", "positive rational value grids",
                                        "passing exact local D projections",
                                        "three complementary cubes",
                                        "distinct positive cube grids"), 0))
        for a, other in combinations(group, 2):
            for b in sorted(set(permutations(other))):
                A, B = tuple(x**3 for x in a), tuple(x**3 for x in b)
                E = e_values(A, B)
                counts["orders"] += 1
                if min(E) <= 0:
                    continue
                counts["positive rational value grids"] += 1
                M = primitive(inverse(A, B))
                D = lam(lines(M)[0])
                passes = local_D(D, allowed)
                counts["passing exact local D projections"] += passes
                e = tuple(map(root, E))
                if None in e:
                    continue
                assert passes
                counts["three complementary cubes"] += 1
                R = (tuple(e[j]*e[k] for j, k in reversed(IJ)),
                     tuple(x*y for x, y in zip(e, a)), tuple(x*y for x, y in zip(e, b)))
                assert verify_edges(lines(R)) == R
                assert len(set(map(sum, ([x**3 for x in row] for row in (*R, *zip(*R)))))) == 1
                if len({x for row in R for x in row}) != 9:
                    continue
                counts["distinct positive cube grids"] += 1
                print("full grid", primitive(R))
                normalized = {tuple(sorted(x/prod(e) for x in line)) for line in lines(R)}
                assert len(normalized) == 6
                if not normalized <= set(group):
                    print("some remaining shapes are outside the enumerated class bucket")
        print(d, "shapes", len(group), dict(counts))


if __name__ == "__main__":
    if len(sys.argv) > 1:
        compatible(sys.argv[1])
    else:
        controls()
