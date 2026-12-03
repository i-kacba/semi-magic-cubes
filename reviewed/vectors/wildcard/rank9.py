#!/usr/bin/env python3
"""The nine cell points are independent on the real cubic-field control.

Control: P = (0, 1147627, 307173627), Q = (-373248, -4492125, -236029032), ninth cell
m = 543202659, L = Q(m^(1/3)) (real embedding).  All nine cells are cubes in L.

Cell points   Z_ij = (4 u_ij, 4 L_ij)        on E  : Y^2 = X^3 + 16 D,
transversal   R_pi = (12 H_pi, -36 N_pi)     on E' : Y^2 = X^3 - 432 D,   phihat(R_pi) = sum_i Z_{i,pi(i)}.

Descent maps (injective on the quotients):
  E(L)/phihat E'(L)  ->  L(sqrt D)^*/cubes,        Z -> Y(Z) - 4 sqrt(D)
  E'(L)/phi E(L)     ->  L(sqrt(-3D))^*/cubes,     R -> Y(R) - 12 sqrt(-3D)

At a prime p = 1 mod 3 where m is a cube and D is a square mod p (and all values are units)
we get degree-one places of the two fields; a cube maps to the trivial cubic character.

The script certifies
  (a) the nine Z-classes have character rank 4 and the six permutation vectors lie in the kernel,
  (b) the six R-classes have character rank 5 with kernel spanned by the sign vector,
  (c) the permutation matrices span a 5-dimensional space mod 3,
  (d) E(L)[3] = 0 and E'(L)[phihat] = 0.
These imply that Z^9 -> E(L), n -> sum n_ij Z_ij, is injective (argument in REPORT.md, section 4).

Standard library only.  Run:  nice -n 19 python3 -B rank9.py
"""
import itertools
import math
import sys

P = [0, 1147627, 307173627]
Q = [-373248, -4492125, -236029032]
M = [[P[i] - Q[j] for j in range(3)] for i in range(3)]
ROOT = [[72, 165, 618], [115, 178, 619], [675, 678, None]]
m9 = M[2][2]
for i in range(3):
    for j in range(3):
        if ROOT[i][j] is not None:
            assert ROOT[i][j] ** 3 == M[i][j]
e1 = lambda v: sum(v)
e2 = lambda v: v[0]*v[1] + v[0]*v[2] + v[1]*v[2]
e3 = lambda v: v[0]*v[1]*v[2]
S, E2, E3 = e1(P) - e1(Q), e2(P) - e2(Q), e3(P) - e3(Q)
D = E2*E2 - 4*S*E3
PERMS = list(itertools.permutations(range(3)))


def sign(pi):
    return 1 if sum(1 for a in range(3) for b in range(a+1, 3) if pi[a] > pi[b]) % 2 == 0 else -1


def is_prime(n):
    if n < 2:
        return False
    for q in range(2, math.isqrt(n) + 1):
        if n % q == 0:
            return False
    return True


def sqrt_mod(a, p):
    a %= p
    for x in range(p):
        if x * x % p == a:
            return x
    return None


def rank_mod3(rows):
    rows = [r[:] for r in rows]
    rk = 0
    ncol = len(rows[0]) if rows else 0
    for col in range(ncol):
        piv = next((r for r in range(rk, len(rows)) if rows[r][col] % 3), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], -1, 3)
        rows[rk] = [x * inv % 3 for x in rows[rk]]
        for r in range(len(rows)):
            if r != rk and rows[r][col] % 3:
                f = rows[r][col]
                rows[r] = [(x - f * y) % 3 for x, y in zip(rows[r], rows[rk])]
        rk += 1
    return rk


def characters():
    zrows, rrows = [], []
    used = []
    p = 6
    while len(used) < 40 and p < 4000:
        p += 1
        if p % 3 != 1 or not is_prime(p):
            continue
        if D % p == 0 or S % p == 0:
            continue
        w = next(z for z in range(2, p) if pow(z, 3, p) == 1)
        cubes = [t for t in range(1, p) if pow(t, 3, p) == m9 % p]
        s = sqrt_mod(D, p)
        if not cubes or s is None:
            continue
        s3 = sqrt_mod(-3 * D, p)          # exists: -3 is a square mod p
        e = (p - 1) // 3
        dlog = {1: 0, w: 1, w * w % p: 2}
        for t in cubes:                    # the three places of L above p
            c = [[(ROOT[i][j] if ROOT[i][j] is not None else t) % p for j in range(3)] for i in range(3)]
            ok = True
            # --- cell points
            zrow = []
            for i in range(3):
                for j in range(3):
                    b = 1
                    for l in range(3):
                        if l != j:
                            b = b * M[i][l] % p
                    ee = 1
                    for k in range(3):
                        if k != i:
                            ee = ee * M[k][j] % p
                    Lij = (b + ee - S * M[i][j]) % p
                    u = 1
                    for l in range(3):
                        if l != j:
                            u = u * c[i][l] % p
                    for k in range(3):
                        if k != i:
                            u = u * c[k][j] % p
                    assert (Lij * Lij - 4 * pow(u, 3, p) - D) % p == 0
                    val = (4 * Lij - 4 * s) % p
                    if val == 0 or (4 * Lij + 4 * s) % p == 0:
                        ok = False
                        break
                    zrow.append(dlog[pow(val, e, p)])
                if not ok:
                    break
            if not ok:
                continue
            # --- transversal points
            rrow = []
            for pi in PERMS:
                prs = [c[i][pi[k]] * c[k][pi[i]] % p for i in range(3) for k in range(i + 1, 3)]
                a, b, cc = prs
                s1, s2, s3_ = (a + b + cc) % p, (a*b + b*cc + cc*a) % p, a*b*cc % p
                H = (s1*s1 - s2) % p
                N = (pow(s1, 3, p) - s1*s2 - s3_) % p
                assert (4 * pow(H, 3, p) - 3 * N * N - D) % p == 0
                val = (-36 * N - 12 * s3) % p
                if val == 0 or (-36 * N + 12 * s3) % p == 0:
                    ok = False
                    break
                rrow.append(dlog[pow(val, e, p)])
            if not ok:
                continue
            zrows.append(zrow)
            rrows.append(rrow)
            used.append((p, t))
    return used, zrows, rrows


def main():
    ok = True
    print("S =", S, " D =", D, " ninth cell =", m9)
    used, zrows, rrows = characters()
    print("degree-one places used:", len(used), " first primes:", sorted({p for p, _ in used})[:12])

    rz = rank_mod3(zrows)
    perm_vecs = [[1 if PERMS[q][i] == j else 0 for i in range(3) for j in range(3)] for q in range(6)]
    perm_in_kernel = all(sum(a * b for a, b in zip(row, v)) % 3 == 0 for row in zrows for v in perm_vecs)
    print("(a) rank of nine Z-character columns over F_3:", rz, "; permutation vectors in kernel:", perm_in_kernel)
    ok &= (rz == 4) and perm_in_kernel

    rr = rank_mod3(rrows)
    sgn = [sign(pi) % 3 for pi in PERMS]
    sgn_in_kernel = all(sum(a * b for a, b in zip(row, sgn)) % 3 == 0 for row in rrows)
    print("(b) rank of six R-character columns over F_3:", rr, "; sign vector in kernel:", sgn_in_kernel)
    ok &= (rr == 5) and sgn_in_kernel

    rp = rank_mod3(perm_vecs)
    print("(c) rank mod 3 of the six permutation matrices:", rp)
    ok &= (rp == 5)

    # (d) torsion: D < 0, so sqrt(D) is not real; 3|D| is not a rational square, hence not a square in the cubic field L
    t = 3 * abs(D)
    r = math.isqrt(t)
    print("(d) D < 0:", D < 0, "; 3|D| is a rational square:", r * r == t)
    ok &= (D < 0) and (r * r != t)

    print("CONCLUSION: the nine cell points are Z-independent in E_16D(L); rank >= 9" if ok else "CERTIFICATE FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
