"""Independent check of two identities used in ../uniform/REPORT.md.

(1) Tangency lemma 1.1: for an integral additive grid M_ij = P_i - Q_j (cells need not be cubes),
    D = (b_ij - e_ij - S*M_ij)^2 - 4*S*M_ij*e_ij, with b_ij = prod_{l != j} M_il, e_ij = prod_{k != i} M_kj,
    hence D = (b_ij - e_ij)^2 mod M_ij.
(2) Axis Heron identity (my remark): D * (a'b'c')^2 = lambda(a'^2 U_0, b'^2 U_1, c'^2 U_2),
    U_i = prod_j M_ij, (a',b',c') = (P_1-P_2, P_2-P_0, P_0-P_1), lambda(x,y,z)=x^2+y^2+z^2-2xy-2yz-2zx.
Run: python3 -I tangency_check.py
"""
from random import Random
rng = Random(5)
lam = lambda x, y, z: x*x + y*y + z*z - 2*x*y - 2*y*z - 2*z*x
bad1 = bad1m = bad2 = n = 0
for _ in range(20000):
    P = [rng.randrange(-10**6, 10**6) for _ in range(3)]
    Q = [rng.randrange(-10**6, 10**6) for _ in range(3)]
    M = [[P[i] - Q[j] for j in range(3)] for i in range(3)]
    if any(v == 0 for r in M for v in r) or len(set(P)) < 3 or len(set(Q)) < 3: continue
    n += 1
    S = sum(P) - sum(Q)
    e2 = lambda v: v[0]*v[1] + v[0]*v[2] + v[1]*v[2]
    e3 = lambda v: v[0]*v[1]*v[2]
    E2 = e2(Q) - e2(P); E3 = e3(P) - e3(Q)          # g - f = S T^2 - E2 T + E3
    D = E2*E2 - 4*S*E3
    for i in range(3):
        for j in range(3):
            b = 1
            for l in range(3):
                if l != j: b *= M[i][l]
            e = 1
            for k in range(3):
                if k != i: e *= M[k][j]
            if D != (b - e - S*M[i][j])**2 - 4*S*M[i][j]*e: bad1 += 1
            if (D - (b - e)**2) % M[i][j]: bad1m += 1
    a, b_, c = P[1]-P[2], P[2]-P[0], P[0]-P[1]
    U = [M[i][0]*M[i][1]*M[i][2] for i in range(3)]
    if D*(a*b_*c)**2 != lam(a*a*U[0], b_*b_*U[1], c*c*U[2]): bad2 += 1
print("grids", n, "| exact identity failures", bad1, "| congruence failures", bad1m, "| axis Heron failures", bad2)
