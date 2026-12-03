"""Exact interval certificate for a regular two-point real outer-slope fibre."""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, floor


@dataclass(frozen=True)
class Interval:
    lo: Fraction
    hi: Fraction

    def __add__(self, other):
        other = as_interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_interval(other))

    def __rsub__(self, other):
        return as_interval(other) + (-self)

    def __mul__(self, other):
        other = as_interval(other)
        products = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = as_interval(other)
        assert 0 < other.lo or other.hi < 0
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return as_interval(other) / self

    def __pow__(self, exponent):
        assert self.lo >= 0
        return Interval(self.lo**exponent, self.hi**exponent)

    def cbrt(self):
        assert self.lo > 0
        scale = 10**14

        def lower_bound(value):
            lo, hi = 0, scale
            while hi**3 <= scale**3 * value:
                hi *= 2
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if mid**3 <= scale**3 * value:
                    lo = mid
                else:
                    hi = mid
            return lo

        return Interval(Fraction(lower_bound(self.lo), scale), Fraction(lower_bound(self.hi) + 1, scale))

    def enclose(self, scale):
        return (floor(self.lo * scale), ceil(self.hi * scale))


def as_interval(value):
    if isinstance(value, Interval):
        return value
    point = Fraction(value)
    return Interval(point, point)


def data(s):
    # Fix A=1, B=2, C=3 and both near slopes equal to s.
    d = as_interval(34).cbrt()
    p, r = 1 + s, 1 + 2*s
    q, v = (p**3 + 26).cbrt(), (r**3 + 7).cbrt()
    f, g = (q - 3)/(d - 3), (v - 2)/(d - 2)
    f_b = (s*p**2/q**2 - f*4/d**2)/(d - 3)
    f_c = (9/q**2 - 1 - f*(9/d**2 - 1))/(d - 3)
    g_b = (4/v**2 - 1 - g*(4/d**2 - 1))/(d - 2)
    g_c = (s*r**2/v**2 - g*9/d**2)/(d - 2)
    centre = (p**3 + r**3 - 1).cbrt()
    ordered = [as_interval(1), p, r, centre, as_interval(2), v, as_interval(3), q, d]
    return f-g, f_b*g_c-f_c*g_b, (f, g), ordered


def main():
    lo, hi = Fraction(1, 5), Fraction(1, 4)
    assert data(as_interval(lo))[0].lo > 0
    assert data(as_interval(hi))[0].hi < 0
    for _ in range(16):
        midpoint = (lo + hi)/2
        gap = data(as_interval(midpoint))[0]
        if gap.lo > 0:
            lo = midpoint
        else:
            assert gap.hi < 0
            hi = midpoint
    left, right = data(as_interval(lo))[0], data(as_interval(hi))[0]
    _, determinant, far_slopes, ordered = data(Interval(lo, hi))
    assert left.lo > 0 and right.hi < 0 and determinant.hi < 0
    assert all(x.hi < y.lo for x, y in zip(ordered, ordered[1:]))
    assert all(0 < x.lo and x.hi < lo for x in far_slopes)
    print('near slope bracket:', lo, hi)
    print('left and right differences times 10^12:', left.enclose(10**12), right.enclose(10**12))
    print('Jacobian determinant times 10^8:', determinant.enclose(10**8))
    print('far slopes times 10^8:', [x.enclose(10**8) for x in far_slopes])
    print('nine distinct roots times 10^8:', [x.enclose(10**8) for x in ordered])


if __name__ == "__main__":
    main()
