"""Screen combinations of known rational points for a third translated triple."""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt, lcm

from complete import cube_root_floor
from elliptic import SOURCE_PAIRS, three_pair_seed


def add(left, right, modulus=None):
    if left is None or right is None:
        return right if left is None else left
    x, y = left
    u, v = right
    if x == u:
        if y != v or y == 0:
            return None
        numerator, denominator = 3*x*x, 2*y
    else:
        numerator, denominator = v-y, u-x
    slope = numerator / denominator if modulus is None else numerator * pow(denominator, -1, modulus) % modulus
    X = slope*slope - x - u
    Y = slope*(x-X) - y
    return (X, Y) if modulus is None else (X % modulus, Y % modulus)


def multiples(point, radius, modulus=None):
    values = {0: None}
    for n in range(1, radius+1):
        values[n] = add(values[n-1], point, modulus)
        if values[n] is None:
            values[-n] = None
        else:
            x, y = values[n]
            values[-n] = (x, -y if modulus is None else -y % modulus)
    return values


def point_sum(tables, coefficients, modulus=None):
    result = None
    for table, coefficient in zip(tables, coefficients):
        result = add(result, table[coefficient], modulus)
    return result


def mordell_point(d, x, y):
    x, y = Fraction(x), Fraction(y)
    a, b = 12*d/(y-x), -36*d*(x+y)/(y-x)
    assert y**3-x**3 == d and b*b == a**3-432*d*d
    return a, b


def filter_coefficients(generators, bounds, difference, offset):
    candidates = list(product(*(range(-n, n+1) for n in bounds)))
    count = len(candidates)
    for p in range(7, 200, 6):
        if any(p % k == 0 for k in range(2, isqrt(p)+1)) or difference % p == 0:
            continue
        if any(q.denominator % p == 0 for point in generators for q in point):
            continue
        reduced = [tuple(q.numerator * pow(q.denominator, -1, p) % p for q in point) for point in generators]
        tables = [multiples(point, n, p) for point, n in zip(reduced, bounds)]
        cubes = {k**3 % p for k in range(p)}

        def allowed(coefficients):
            point = point_sum(tables, coefficients, p)
            if point is None or point[0] == 0:
                return True  # The target can have a pole in this chart.
            x, y = point
            root = (-y-36*difference) * pow(6*x, -1, p) % p
            return (root**3+offset) % p in cubes

        assert allowed((1, 0) + (0,)*(len(bounds)-2)) and allowed((0, 1) + (0,)*(len(bounds)-2))
        candidates = [coefficients for coefficients in candidates if allowed(coefficients)]
    return candidates, count


def exact_cube_root(q):
    if q <= 0:
        return None
    x, y = cube_root_floor(q.numerator), cube_root_floor(q.denominator)
    if x**3 == q.numerator and y**3 == q.denominator:
        return Fraction(x, y)
    return None


def check(pairs, i, j, extra=None):
    k = 3-i-j
    difference = pairs[j][0]**3-pairs[i][0]**3
    offset = pairs[k][0]**3-pairs[i][0]**3
    generators = [mordell_point(difference, pairs[i][t], pairs[j][t]) for t in range(2)]
    bounds = [20, 20]
    if extra is not None:
        generators.append(mordell_point(difference, *extra))
        bounds.append(8)
    candidates, count = filter_coefficients(generators, bounds, difference, offset)
    tables = [multiples(point, n) for point, n in zip(generators, bounds)]
    seen = set()
    for coefficients in candidates:
        point = point_sum(tables, coefficients)
        if point is None or point[0] == 0 or point in seen:
            continue
        seen.add(point)
        a, b = point
        x = (-b-36*difference)/(6*a)
        y = (-b+36*difference)/(6*a)
        assert y**3-x**3 == difference
        z = exact_cube_root(x**3+offset)
        if x <= 0 or y <= 0 or z is None:
            continue
        roots = {r for pair in pairs for r in pair} | {x, y, z}
        if len(roots) == 9:
            scale = lcm(*(r.denominator for r in roots))
            column = {i: x, j: y, k: z}
            grid = [tuple(int(scale*r) for r in (*pair, column[row])) for row, pair in enumerate(pairs)]
            print('WITNESS additive grid of roots', grid)
            return True
    print(f'pair={i},{j} coefficients={count} modular_survivors={len(candidates)} exact_affine_points={len(seen)}')
    return False


if __name__ == '__main__':
    for label, pairs in [('source', SOURCE_PAIRS), ('3P', three_pair_seed())]:
        print(label, flush=True)
        for i, j in combinations(range(3), 2):
            if check(pairs, i, j, (51, 162) if label == 'source' and (i,j) == (0,1) else None):
                raise SystemExit
