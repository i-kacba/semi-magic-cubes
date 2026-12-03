from fractions import Fraction as F
class Q2:  # a + b*sqrt(2)
    def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
    def __add__(s, o): return Q2(s.a+o.a, s.b+o.b)
    def __sub__(s, o): return Q2(s.a-o.a, s.b-o.b)
    def __mul__(s, o): return Q2(s.a*o.a + 2*s.b*o.b, s.a*o.b + s.b*o.a)
    def __eq__(s, o): return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def __repr__(s): return f"({s.a}{'+' if s.b>=0 else ''}{s.b}r2)"
def cube(t): return t*t*t
x = [Q2(18, 17), Q2(18, -17), Q2(-42)]
assert cube(x[0]) + cube(x[1]) + cube(x[2]) == Q2(0)
X = [cube(t) for t in x]
# tangent point of x on X^3+Y^3+Z^3=0 gives a second, non-proportional Fermat triple
y = [x[0]*(X[1]-X[2]), x[1]*(X[2]-X[0]), x[2]*(X[0]-X[1])]
assert cube(y[0]) + cube(y[1]) + cube(y[2]) == Q2(0)
M = [[cube(x[i]*y[j]) for j in range(3)] for i in range(3)]
rows = [M[i][0]+M[i][1]+M[i][2] for i in range(3)]; cols = [M[0][j]+M[1][j]+M[2][j] for j in range(3)]
cells = [M[i][j] for i in range(3) for j in range(3)]
print("row/col sums all zero:", all(s == Q2(0) for s in rows+cols))
print("nine cubes distinct and nonzero:", len(set(cells)) == 9 and all(not (c == Q2(0)) for c in cells))
# additive-grid form A[r][s] = M[1+r+2s][r+s] (indices mod 3)
A = [[M[(1+r+2*s) % 3][(r+s) % 3] for s in range(3)] for r in range(3)]
print("additive grid identities hold:", all(A[r][s] + A[0][0] == A[r][0] + A[0][s] for r in range(3) for s in range(3)))
print("roots x:", x, " y:", y)
