"""Referee: the rational line (-3,-2,1), d=432, is a genuine packet that is a boundary configuration modulo 3."""
from fractions import Fraction as F
k = 16 * 432
def add(P, Q):
    (x1, y1), (x2, y2) = P, Q
    lam = F(3 * x1 * x1, 2 * y1) if P == Q else F(y2 - y1, x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)
a, b, c = -3, -2, 1
assert (a**3 + b**3 - c**3) ** 2 - 4 * a**3 * b**3 == 432
co = [a, b, c]
s = sum(z**3 for z in co)
marks = [(4 * co[(i + 1) % 3] * co[(i + 2) % 3], 4 * (2 * co[i] ** 3 - s)) for i in range(3)]
assert all(y * y == x**3 + k for x, y in marks)
P = marks[2]
assert marks[1] == add(P, P) and marks[0] == add(P, add(P, P))
y = [m[1] for m in marks]
assert y[0] * y[1] + y[0] * y[2] + y[1] * y[2] == -k
print('line (-3,-2,1), D=432, v=1: marks', marks, '= (3P, 2P, P) with P =', P)
print('modulo 3E(Q) this is (O, -P, P): a boundary configuration at modulus 3, but 3P is not O')
