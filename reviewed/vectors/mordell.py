# Grid Mordell curve: for an additive grid A[r][s] = P[r] - Q[s], h(T) = g(T) - f(T) is quadratic,
# h(P_i) = prod_j (P_i - Q_j), h(Q_j) = -prod_i (Q_j - P_i).  With X = 4*S*y, Y = 4*S*(2*S*T - E2):
#   Y^2 = X^3 + K,  K = 16 S^2 (E2^2 - 4 S E3).
from fractions import Fraction as Fr
from math import gcd, isqrt
def icbrt(n):
    s = -1 if n < 0 else 1; n = abs(n); r = round(n ** (1/3))
    for c in (r-1, r, r+1):
        if c**3 == n: return s*c
    return None
# eight-cube example from the manuscript (semi-magic arrangement), J is not a cube
J = 1844553808
M = [[394**3, 555**3, 1221**3], [74**3, J, 592**3], [1258**3, 333**3, 291**3]]
A = [[M[(1+r+2*s) % 3][(r+s) % 3] for s in range(3)] for r in range(3)]
assert all(A[r][s] + A[0][0] == A[r][0] + A[0][s] for r in range(3) for s in range(3))
Q = [0, A[0][0]-A[0][1], A[0][0]-A[0][2]]; P = [A[r][0] for r in range(3)]
assert all(P[r]-Q[s] == A[r][s] for r in range(3) for s in range(3))
e1 = lambda v: sum(v); e2 = lambda v: v[0]*v[1]+v[0]*v[2]+v[1]*v[2]; e3 = lambda v: v[0]*v[1]*v[2]
S, E2, E3 = e1(P)-e1(Q), e2(P)-e2(Q), e3(P)-e3(Q)
K = 16*S*S*(E2*E2 - 4*S*E3)
h = lambda T: S*T*T - E2*T + E3
print("magic sum S =", S, " K =", K)
pts = {}
for r in range(3):
    v = icbrt(h(P[r])); assert h(P[r]) == A[r][0]*A[r][1]*A[r][2]
    if v is not None: pts["A%d" % r] = (Fr(4*S*v), Fr(4*S*(2*S*P[r]-E2)))
for s in range(3):
    w = icbrt(h(Q[s])); assert h(Q[s]) == A[0][s]*A[1][s]*A[2][s]
    if w is not None: pts["B%d" % s] = (Fr(4*S*w), Fr(4*S*(2*S*Q[s]-E2)))
for k, (X, Y) in pts.items(): assert Y*Y == X**3 + K
print("rational points on Y^2 = X^3 + K:", sorted(pts))
def add(p, q):
    if p is None: return q
    if q is None: return p
    (x1, y1), (x2, y2) = p, q
    if x1 == x2 and y1 == -y2: return None
    lam = (3*x1*x1) / (2*y1) if p == q else (y2-y1) / (x2-x1)
    x3 = lam*lam - x1 - x2
    return (x3, lam*(x1-x3) - y1)
neg = lambda p: None if p is None else (p[0], -p[1])
def sqrt_den(x):
    d = x.denominator; r = isqrt(d); assert r*r == d; return r
for a in sorted(k for k in pts if k[0] == "A"):
    for b in sorted(k for k in pts if k[0] == "B"):
        r, s = int(a[1]), int(b[1])
        D = add(pts[a], neg(pts[b])); d = sqrt_den(D[0])
        g = icbrt(A[r][s])
        print(f"  {a}-{b}: cell root g = {g}, denominator of X(A-B) = d^2 with d = {d};  d/g = {Fr(d, g)},  gcd(d,g) = {gcd(d, g)}")
