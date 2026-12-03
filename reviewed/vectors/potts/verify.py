from dataclasses import dataclass
from decimal import Decimal as Dec, getcontext
from fractions import Fraction
from itertools import permutations, product
from math import isqrt
from pathlib import Path

getcontext().prec = 100


@dataclass(frozen=True)
class Cyclotomic:
    # Components in the basis 1, omega, with omega^2 + omega + 1 = 0.
    a: Dec = Dec(0)
    b: Dec = Dec(0)

    def __add__(self, other):
        other = lift(other)
        return Cyclotomic(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Cyclotomic(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-lift(other))

    def __rsub__(self, other):
        return lift(other) + (-self)

    def __mul__(self, other):
        other = lift(other)
        return Cyclotomic(self.a * other.a - self.b * other.b,
                          self.a * other.b + self.b * (other.a - other.b))

    __rmul__ = __mul__

    def conjugate(self):
        return Cyclotomic(self.a - self.b, -self.b)

    def __truediv__(self, other):
        other = lift(other)
        norm = (other * other.conjugate()).a
        numerator = self * other.conjugate()
        return Cyclotomic(numerator.a / norm, numerator.b / norm)

    def __abs__(self):
        return (self * self.conjugate()).a.sqrt()


def lift(value):
    return value if isinstance(value, Cyclotomic) else Cyclotomic(Dec(value))


def cube_root(n):
    return (Dec(n).ln() / 3).exp()


def pair_weights(p, q, m, l):
    x, y, z, w = p
    X, Y, Z, W = q
    u, v, P, Q = x * Y, y * X, z * W, Z * w
    powers = (Cyclotomic(1), Cyclotomic(0, 1), Cyclotomic(-1, -1))
    regular = [powers[0]]
    barred = [powers[0]]
    for j in (1, 2):
        regular.append(regular[-1] * (l * w * Y - powers[j] * z * X)
                       / (l * W * y - powers[j] * x * Z))
        barred.append(barred[-1] * (m * (powers[1] * P - powers[j] * Q))
                      / (u - powers[j] * v))
    eigenvalues = [sum(barred[n] * powers[(j * n) % 3] for n in range(3))
                   for j in range(3)]
    determinant = eigenvalues[0] * eigenvalues[1] * eigenvalues[2]
    f3 = determinant / (regular[1] * regular[2])
    if all((w, W)):
        expected = 3 * (P * P * v * v + P * Q * u * v + Q * Q * u * u)
        expected /= (u * u + u * v + v * v) * (P * P + P * Q + Q * Q)
        assert abs(eigenvalues[1] * eigenvalues[1].conjugate() - expected) < Dec("1e-88")
    return regular, barred, f3


def check_star(points, a, c):
    m, l = cube_root(a), cube_root(c)
    pairs = {(i, j): pair_weights(points[i], points[j], m, l)
             for i, j in permutations(range(3), 2)}
    error = Dec(0)
    for i, j, k in permutations(range(3)):
        Wpq, Bpq, Fpq = pairs[i, j]
        Wpr, Bpr, Fpr = pairs[i, k]
        Wqr, Bqr, Fqr = pairs[j, k]
        scalar = sum(Bqr[-d % 3] * Wpr[-d % 3] * Bpq[d] for d in range(3))
        error = max(error, abs(scalar * scalar * scalar - Fpq * Fqr / Fpr))
        for s, t, u in product(range(3), repeat=3):
            lhs = sum(Bqr[(t-d) % 3] * Wpr[(s-d) % 3] * Bpq[(d-u) % 3]
                      for d in range(3))
            rhs = scalar * Wpq[(s-t) % 3] * Bpr[(t-u) % 3] * Wqr[(s-u) % 3]
            error = max(error, abs(lhs - rhs))
    return error


def recover(a, c, cubes):
    chains = []
    for difference in range(1, 20000):
        if difference ** 3 >= a:
            break
        if a % difference:
            continue
        discriminant = 12 * (a // difference) - 3 * difference ** 2
        if discriminant <= 0:
            continue
        root = isqrt(discriminant)
        if root * root != discriminant:
            continue
        numerator = root - 3 * difference
        if numerator <= 0 or numerator % 6:
            continue
        x = numerator // 6
        y = x + difference
        z = cubes.get(x ** 3 + c)
        if z is not None:
            assert y ** 3 - x ** 3 == a
            chains.append((x, y, z, 1))
    return sorted(chains)


def modular_f3(p, q, ell, omega, m, l):
    x, y, z, _ = p
    X, Y, Z, _ = q
    u, v = x * Y, y * X
    regular, barred = [1], [1]
    try:
        for j in (1, 2):
            phase = pow(omega, j, ell)
            regular.append(regular[-1] * (l * Y - phase * z * X)
                           * pow((l * y - phase * x * Z) % ell, -1, ell) % ell)
            barred.append(barred[-1] * m * (omega * z - phase * Z)
                          * pow((u - phase * v) % ell, -1, ell) % ell)
        s, t = barred[1:]
        determinant = 1 + s ** 3 + t ** 3 - 3 * s * t
        f3 = determinant * pow(regular[1] * regular[2] % ell, -1, ell) % ell
    except ValueError:
        return None
    return f3


def find_noncube(p, q, a, c):
    for ell in range(7, 2500, 6):
        if any(ell % d == 0 for d in range(2, isqrt(ell) + 1)):
            continue
        if a * c % ell == 0:
            continue
        m = next((x for x in range(1, ell) if pow(x, 3, ell) == a % ell), None)
        l = next((x for x in range(1, ell) if pow(x, 3, ell) == c % ell), None)
        if m is None or l is None:
            continue
        omega = next(x for x in range(2, ell) if pow(x, 3, ell) == 1)
        for zeta, m_phase, l_phase in product((omega, pow(omega, 2, ell)),
                                             range(3), range(3)):
            mm, ll = m * pow(omega, m_phase, ell) % ell, l * pow(omega, l_phase, ell) % ell
            f3 = modular_f3(p, q, ell, zeta, mm, ll)
            if f3 and pow(f3, (ell - 1) // 3, ell) != 1:
                return ell, zeta, mm, ll, f3, pow(f3, (ell - 1) // 3, ell)
    return None


def main():
    a, c = 7, 19
    points = [(Dec(x), cube_root(x ** 3 + a), cube_root(x ** 3 + c), Dec(1))
              for x in (1, 2, 4)]
    error = check_star(points, a, c)
    print(f"Positive real ordered triples, a={a} c={c}: max residual {error:.4E}")
    assert error < Dec("1e-88")
    error = check_star([*points[:2], (Dec(1), Dec(1), Dec(1), Dec(0))], a, c)
    print(f"Real triple with rational infinity: max residual {error:.4E}")
    assert error < Dec("1e-88")
    _, _, f3 = pair_weights(points[0], points[1], cube_root(a), cube_root(c))
    wpq, bpq, _ = pair_weights(points[0], points[1], cube_root(a), cube_root(c))
    wpr, _, _ = pair_weights(points[0], points[2], cube_root(a), cube_root(c))
    _, bqr, _ = pair_weights(points[1], points[2], cube_root(a), cube_root(c))
    scalar = sum(bqr[-d % 3] * wpr[-d % 3] * bpq[d] for d in range(3))
    print("R in the basis (1, omega):", f"{scalar.a:.12f}", f"{scalar.b:.12f}")
    assert f3 != 0 and wpq[1].b != 0

    source = Path(__file__).resolve().parents[3] / "evidence/seeds-20000.txt"
    cubes = {x ** 3: x for x in range(1, 20001)}
    checked = 0
    norm_example = None
    for row in source.read_text().splitlines():
        a, c = map(int, row.split())
        chains = recover(a, c, cubes)
        assert len(chains) == 2, (a, c, chains)
        (x, y, z, _), (X, Y, Z, _) = chains
        assert x ** 3 * X ** 3 != a * c
        u, v = x * Y, y * X
        r = Fraction(3 * (z * z * v * v + z * Z * u * v + Z * Z * u * u),
                     (u * u + u * v + v * v) * (z * z + z * Z + Z * Z))
        assert 0 < r < 1
        assert c * Y ** 3 - z ** 3 * X ** 3 == c * y ** 3 - Z ** 3 * x ** 3
        assert u ** 3 - v ** 3 == a * (z ** 3 - Z ** 3)
        if checked == 0:
            print("First seed", a, c, chains, "r =", r)
            witness = find_noncube(*chains, a, c)
            assert witness == (379, 51, 168, 48, 333, 327)
            print("First seed finite-field noncube witness:", witness)
            assert pow(140, 2, 379) * 168 % 379 == 48
            assert pow(25, 6, 379) * c % 379 == (c - a) % 379
            assert (666 * y - 387 * x * Z) % 1129 == 0
            assert (666 * Y - 387 * z * X) % 1129 == 860
            norm_example = (a, c, chains)
        checked += 1
    print(f"Exact two-chain controls: {checked}")
    assert norm_example is not None
    a, c, chains = norm_example
    points = [tuple(map(Dec, chain)) for chain in chains] + [(Dec(1), Dec(1), Dec(1), Dec(0))]
    error = check_star(points, a, c)
    print(f"First seed plus rational infinity: max residual {error:.4E}")
    assert error < Dec("1e-88")


if __name__ == "__main__":
    main()
