"""PROVEN constants for the cyclic-packet inequalities (REPORT.md section 1), with outward rounding.

All logarithms are evaluated in floating point and then rounded outward to 6 decimals, which
dominates any floating-point error by many orders of magnitude.
"""
from fractions import Fraction as Fr
from math import log, sqrt, ceil, floor

def up(x, q=10**6):   return Fr(ceil(x * q), q)
def down(x, q=10**6): return Fr(floor(x * q), q)

L2, L3 = log(2), log(3)
J = 2 + sqrt(8)                       # real tropical defect ratio bound (D > 0); 4 for D < 0
U = log(1.5) / 3                      # Xi_inf <= U           (Lemma 2.2 of the Gram report)
Lp = (log(2) + 0.5 * log(1.1)) / 3    # Xi_inf >= -Lp, D > 0  (referee B_+ / 3)
Lm = log(2) / 3                       # Xi_inf >= -Lm, D < 0
# delta_inf = mu_c(inf) - 2 x_{inf,c}: exp(6 delta) in [1/(65536*20*J^2), 4*5324]  (referee case bounds)
DELTA_LO = -log(65536 * 20 * J * J) / 6
DELTA_HI = log(4 * 5324) / 6
# residual E = R_2 + R_3 + dXi_inf, R_2 in [0, 2/3 log 2], R_3 in [-log 3, 0]
E_LO = {+1: -L3 - Lp - 2 * U, -1: -L3 - Lm - 2 * U}
E_HI = {+1: 2 * L2 / 3 + U + 2 * Lp, -1: 2 * L2 / 3 + U + 2 * Lm}
XI_LO = {+1: -L3 / 4 - Lp, -1: -L3 / 4 - Lm}
XI_HI = L2 / 3 + U

O_LO = down(min(E_LO[s] for s in (1, -1)) + DELTA_LO)
O_HI = up(max(E_HI[s] for s in (1, -1)) + DELTA_HI)
X_LO = down(min(XI_LO.values()))
X_HI = up(XI_HI)
G0 = Fr(74, 1000)                     # hhat(G) > 0.074 for every rational nontorsion point (packet report section 3)
CU = (-2 * X_LO + O_HI) / 2           # (U_i): (n_j n_k - n_i^2) g <= CU - K
CL = -(X_LO + O_LO)                   # (L_i): -(2 n_j n_k + n_i^2) g <= CL - K

if __name__ == '__main__':
    print(f"delta_inf in [{DELTA_LO:.6f}, {DELTA_HI:.6f}]")
    for s in (1, -1):
        print(f"sign D {s:+d}: E in [{E_LO[s]:.6f}, {E_HI[s]:.6f}], Xi in [{XI_LO[s]:.6f}, {XI_HI:.6f}]")
    print(f"outward: O = delta + E in [{float(O_LO)}, {float(O_HI)}], Xi in [{float(X_LO)}, {float(X_HI)}]")
    print(f"CU = {CU} = {float(CU):.6f},  CL = {CL} = {float(CL):.6f},  g0 = {G0}")
