# Height-pairing matrix of the rational cell points Z_ij on Y^2 = X^3 + 16 D for eight-cube control grids,
# normalised by the main term.  Writes a GP script and prints its output.
import subprocess, sys
from fractions import Fraction as Fr
GP = sys.argv[1]
def icbrt(n):
    if n < 0:
        r = icbrt(-n); return None if r is None else -r
    r = round(n ** (1/3))
    for c in range(max(r-2, 0), r+3):
        if c**3 == n: return c
    return None
controls = {
 'A': ((0, 4118877, 9667693), (-132651, -307546875, -1520875)),
 'B': ((0, 44027928, 334525464), (-2628072, -185193000, -71473375)),
 'C': ((0, 1147627, 307173627), (-373248, -4492125, -236029032)),
}
gp = ['default(realprecision, 38);']
for name, (P, Q) in controls.items():
    M = [[P[i]-Q[j] for j in range(3)] for i in range(3)]
    roots = [[icbrt(M[i][j]) for j in range(3)] for i in range(3)]
    S = sum(P)-sum(Q)
    e = lambda v: (sum(v), v[0]*v[1]+v[0]*v[2]+v[1]*v[2], v[0]*v[1]*v[2])
    eP, eQ = e(P), e(Q)
    D = (eP[1]-eQ[1])**2 - 4*S*(eP[2]-eQ[2])
    pts = []; labels = []
    for i in range(3):
        for j in range(3):
            arms_row = [(i, l) for l in range(3) if l != j]; arms_col = [(k, j) for k in range(3) if k != i]
            if any(roots[a][b] is None for a, b in arms_row + arms_col): continue
            b_ = M[arms_row[0][0]][arms_row[0][1]] * M[arms_row[1][0]][arms_row[1][1]]
            e_ = M[arms_col[0][0]][arms_col[0][1]] * M[arms_col[1][0]][arms_col[1][1]]
            u = 1
            for a, b in arms_row + arms_col: u *= roots[a][b]
            L = b_ + e_ - S*M[i][j]
            assert (4*L)**2 == (4*u)**3 + 16*D
            pts.append((4*u, 4*L)); labels.append(f"{i}{j}")
    missing = [(i, j) for i in range(3) for j in range(3) if roots[i][j] is None]
    gp.append(f'print("control {name}: missing {missing}, cells {labels}, sign(D) = {1 if D > 0 else -1}, log|16D| = ", log(abs(16*{D})));')
    gp.append(f'E = ellinit([0,0,0,0,16*({D})]);')
    gp.append('P = [' + ', '.join(f'[{x},{y}]' for x, y in pts) + '];')
    gp.append(f'H = ellheightmatrix(E, P); n = log(abs(16*({D})))/3;')
    gp.append('for(i=1,#P, print(vector(#P, j, round(1000*H[i,j]/n)/1000.)));')
    gp.append('print("det/n^5 = ", matdet(H)/n^#P);')
open('gram.gp', 'w').write('\n'.join(gp) + '\nquit;\n')
out = subprocess.run(['nice', '-n', '19', GP, '-q', '-f', 'gram.gp'], capture_output=True, text=True, timeout=240)
print(out.stdout); print(out.stderr[-600:])
