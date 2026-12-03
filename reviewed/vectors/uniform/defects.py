"""Exact line-defect sets T on the 400 eight-cube controls.

For each control the two transversals through the non-cube cell have six cube cells
off the transversal, hence a rational Fermat line and three rational cell classes
z = (L + s)/2, s^2 = D, of cube norm u^3.  The line class is the common difference
of the three cell classes.  A defect prime of the line is a prime p (odd, != 3) that
splits in Q(sqrt D) and at which the valuation rows of two cell classes differ mod 3.

Checked statements (section 1 of REPORT.md):
  (D1) every defect prime divides gcd(D, u_a u_b u_c) and p^2 | D;
  (D2) if p^k || c_ij for a cube cell (i,j), then D = (b_ij - e_ij)^2 mod p^(3k);
       in particular p | D implies p^2 | D;
  (D3) transverse contact (p || exactly one arm root of a cell, v_p(D) = 2, p split)
       always gives the valuation row (1,2) for that cell.
"""
from collections import Counter
from math import prod
import common as c

I3 = range(3)


def cell_data(P, Q, i, j, M):
    S, E2, E3, D = c.invariants(P, Q)
    b = prod(M[i][l] for l in I3 if l != j)
    e = prod(M[k][j] for k in I3 if k != i)
    L = b + e - S * M[i][j]
    u3 = b * e
    assert L * L - 4 * u3 == D
    return L, u3, b, e


def val_row(L, D, p, kmax):
    """(v_p(L+s), v_p(L-s)) for a p-adic square root s of D, or None if p does not split."""
    v = c.vp(D, p)
    if v % 2:
        return None
    unit = D // p ** v
    N = kmax + v + 6
    r = c.sqrt_mod_pk(unit, p, N)
    if r is None:
        return None
    s = r * p ** (v // 2)
    mod = p ** (N + v // 2)
    out = []
    for sign in (1, -1):
        x = (L + sign * s) % mod
        out.append(c.vp(x, p) if x else 10 ** 6)
    return tuple(out)


def main():
    stats = Counter()
    defect_primes = Counter()
    examples = []
    sizes = Counter()
    for num, (P, Q) in enumerate(c.controls(400), 1):
        M = c.cells(P, Q)
        S, E2, E3, D = c.invariants(P, Q)
        roots = [[c.icbrt(M[i][j]) for j in I3] for i in I3]
        hole = [(i, j) for i in I3 for j in I3 if roots[i][j] is None]
        assert len(hole) == 1
        hi, hj = hole[0]
        for perm in c.PERMS:
            if perm[hi] != hj:
                continue
            stats['lines'] += 1
            tr = [(i, perm[i]) for i in I3]
            data = []
            for (i, j) in tr:
                L, u3, b, e = cell_data(P, Q, i, j, M)
                u = c.icbrt(u3)
                assert u is not None
                arms = [roots[i][l] for l in I3 if l != j] + [roots[k][j] for k in I3 if k != i]
                assert all(a is not None for a in arms) and prod(arms) == u
                data.append((L, u, b, e, arms))
            cand = set()
            for L, u, b, e, arms in data:
                f, rest = c.small_factor(u, 10 ** 5)
                assert rest == 1
                cand |= set(f)
            T = set()
            for p in sorted(cand):
                if p in (2, 3) or D % p:
                    continue
                kmax = max(3 * c.vp(u, p) for L, u, b, e, arms in data)
                rows = [val_row(L, D, p, kmax) for L, u, b, e, arms in data]
                # (D2): for every cube cell (i,j) with p | c_ij:  D = (b_ij - e_ij)^2 mod p^(3k)
                for i in I3:
                    for j in I3:
                        r = roots[i][j]
                        if r is not None and r % p == 0:
                            Lc, u3c, bc, ec = cell_data(P, Q, i, j, M)
                            stats['D2 tested'] += 1
                            assert (D - (bc - ec) ** 2) % p ** (3 * c.vp(r, p)) == 0
                            assert c.vp(D, p) >= 2
                # (D3): transverse contact gives the row (1,2)
                for (L, u, b, e, arms), row in zip(data, rows):
                    hit = [a for a in arms if a % p == 0]
                    if len(hit) == 1 and c.vp(hit[0], p) == 1 and c.vp(D, p) == 2 and row is not None:
                        stats['D3 tested'] += 1
                        assert sorted(row) == [1, 2], (num, p, row)
                if rows[0] is None:
                    stats['candidate nonsplit'] += 1
                    continue
                stats['candidate split'] += 1
                d01 = (rows[0][0] - rows[1][0]) % 3
                d12 = (rows[1][0] - rows[2][0]) % 3
                assert d01 == d12, 'common difference'
                assert sum((r[0] + r[1]) % 3 for r in rows) == 0
                assert sum(r[0] for r in rows) % 3 == 0
                if d01:
                    T.add(p)
                    assert c.vp(D, p) >= 2          # (D1)
                    defect_primes[p] += 1
                    if len(examples) < 8:
                        examples.append((num, perm, p, c.vp(D, p), rows))
            sizes[len(T)] += 1
            stats['lines with T nonempty'] += bool(T)
    print('controls: 400, rational lines:', stats['lines'])
    for k in sorted(stats):
        print(f'  {k}: {stats[k]}')
    print('distribution of |T| (odd p != 3):', dict(sorted(sizes.items())))
    print('defect primes by frequency:', sorted(defect_primes.items(), key=lambda t: -t[1])[:25])
    print('largest defect prime:', max(defect_primes) if defect_primes else None)
    print('examples (control, perm, p, v_p(D), valuation rows of the three cells):')
    for ex in examples:
        print('  ', ex)


if __name__ == '__main__':
    main()
