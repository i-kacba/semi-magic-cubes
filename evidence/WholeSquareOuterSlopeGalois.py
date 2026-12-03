"""Verify two finite-field corner and centre monodromy certificates."""

from sympy import GF, Poly, factorint, symbols


t = symbols('T')
CASES = [
    {
        "p": 23,
        "roots": [1,10,2,4,17,7,22,6,13],
        "slopes": [12,14,21,16],
        "k": 2,
        "target": 18,
        "degrees": [1,1,2,5,13],
        "B": [5,8,-3,-1,11,10,4,-8,0,-9,-5,3,3,3,11,11,10,6,-1,6,7,5,-3,-2,-2,11],
        "C": [-3,-4,3,10,-9,-8,1,10,-3,-1,0,-9,-4,7,1,2,0,-8,2,4,-5,7,4,7,5,10,-1],
        "eliminant": [1,8,7,-4,7,11,1,-4,-9,-8,-3,7,10,1,-2,1,-2,-5,-10,5,5,2,-9,-8,8,2,9,-5],
        "exceptional": [1,-5,1,7,-1,-8],
        "factors": [[1,5],[1,10],[1,1,-11],[1,2,0,2,11,-1],[1,-5,6,-9,-4,2,2,-7,4,3,-1,0,11,4]],
        "fixed_centres": [[18,12],[13,2]],
        "centre_norm": 10,
    },
    {
        "p": 61,
        "roots": [1,6,59,8,33,14,12,45,3],
        "slopes": [43,26,37,50],
        "k": 2,
        "target": 10,
        "degrees": [1,1,20],
        "B": [-25,-27,-12,-27,-29,-14,-5,-14,6,5,-19,28,5,15,15,29,-5,1,-5,12,-23,-27,24,-9,19,-25,1],
        "C": [-1,-7,-25,-18,3,-3,-12,19,26,17,27,-26,24,-14,-13,24,-3,27,12,0,20,-12,23,-24,-11,1,27],
        "eliminant": [1,1,-18,-16,21,-29,-7,-13,-9,-16,19,-23,15,-8,12,-11,1,25,-5,21,-4,-28,15,-13,13,5,-29,9],
        "exceptional": [1,-9,-29,19,-19,-20],
        "factors": [[1,-28],[1,-10],[1,-13,-2,-30,-13,9,-14,-4,-27,15,-28,24,26,-26,6,-24,21,-28,-1,3,16]],
        "fixed_centres": [[28,18],[10,27]],
        "centre_norm": 10,
    },
    {
        "p": 61,
        "roots": [1,6,35,8,26,14,34,36,3],
        "slopes": [5,55,53,15],
        "k": 2,
        "target": 23,
        "degrees": [1,1,6,14],
        "B": [-30,-11,3,-27,24,30,3,-23,17,-29,-1,20,6,18,22,-20,29,-10,13,-10,21,19,25,-8,-12,17,-19],
        "C": [-6,-4,22,-30,0,-22,-1,-3,-23,29,-8,23,18,5,-23,13,-25,-26,15,-5,27,4,23,-21,0,3,3],
        "eliminant": [1,-30,23,-7,1,21,28,10,21,2,9,0,-26,-22,28,-4,-6,-7,-28,3,-10,29,-1,-7,25,-27,-8,-14],
        "exceptional": [1,-6,-1,20,28,22],
        "factors": [[1,17],[1,-23],[1,1,-12,-27,3,6,15],[1,-19,11,-28,-19,-30,-11,0,-16,13,-3,19,18,15,5]],
        "fixed_centres": [[44,29],[23,27]],
        "centre_norm": 53,
    },
]


def verify_irreducible(factor, prime):
    x = Poly(t, t, domain=factor.domain).rem(factor)
    x_power = x
    degree = factor.degree()
    tests = {degree // q for q in factorint(degree)}
    for i in range(1, degree + 1):
        x_power = (x_power**prime).rem(factor)
        if i in tests:
            assert factor.gcd(x_power - x).is_one
    assert x_power == x


def verify(case):
    prime = case['p']
    field = GF(prime)
    s, s_far, v, v_far = case['slopes']
    poly, b, c, exceptional = (Poly(case[key], t, domain=field)
                                for key in ('eliminant', 'B', 'C', 'exceptional'))
    d = Poly(t, t, domain=field) - b - case['k']*c

    def cube(f):
        return (f**3).rem(poly)

    phases = {x for x in range(2, prime) if x**3 % prime == 1}
    assert not set(case['slopes']) & ({0, 1} | {-x % prime for x in phases})
    for u0, u2 in [(s, s_far), (v, v_far)]:
        assert (u0**3-u2**3) % prime and ((1-u0)**3-(1-u2)**3) % prime
    assert poly.degree() == 27 and poly.LC() == 1 and poly.gcd(poly.diff()).is_one
    assert (cube(b) - 1 - cube(d) + cube(c)).is_zero
    assert (cube(1-s+s*b) - 1 - cube((1-s_far)*c+s_far*d) + cube(c)).is_zero
    assert (cube(1-v+v*c) - 1 - cube((1-v_far)*b+v_far*d) + cube(b)).is_zero
    assert exceptional.degree() == 5
    assert exceptional == poly.gcd(b-1).lcm(poly.gcd(c-1))
    rest = poly.exquo(exceptional)
    factors = [Poly(coefficients, t, domain=field) for coefficients in case['factors']]
    product = Poly(1, t, domain=field)
    for f in factors:
        verify_irreducible(f, prime)
        product *= f
    assert product == rest and sorted(f.degree() for f in factors) == case['degrees']
    centre = cube(1-s+s*b) + cube(1-v+v*c) - 1
    assert rest.gcd(centre).is_one
    norm = int(rest.resultant(centre)) % prime
    assert norm == case['centre_norm']
    fixed = [(-int(f.TC()) % prime, int(centre.eval(-f.TC())) % prime)
             for f in factors if f.degree() == 1]
    assert fixed == [tuple(pair) for pair in case['fixed_centres']]
    a0, b0, c0, d0, p0, q0, r0, s0, e0 = case['roots']
    x0 = case['target']
    assert a0 == 1 and rest.eval(x0) % prime == 0
    assert [z.eval(x0) % prime for z in (b, c, d)] == [b0, c0, d0]
    assert (e0**3-p0**3-r0**3+1) % prime == 0
    assert centre.eval(x0) % prime == e0**3 % prime
    if prime == 23:
        assert len(factors) % 2 == 1 and 13 in case['degrees']
    elif case['slopes'] == [5, 55, 53, 15]:
        assert len(factors) % 2 == 0 and pow(norm, (prime-1)//3, prime) == 1
    else:
        assert len(factors) % 2 == 1
        assert prime % 3 == 1 and all(d % 3 for d in case['degrees'])
        cube_characters = {pow(m, (prime-1)//3, prime) for _, m in fixed}
        assert 1 in cube_characters and len(cube_characters) > 1
        assert pow(norm, (prime-1)//3, prime) != 1
    print('prime, slopes, residual Frobenius cycles:', prime, case['slopes'], case['degrees'])
    print('fixed T, corners (B,C,D), centre value:',
          [(r, [int(z.eval(r)) % prime for z in (b, c, d)], m) for r, m in fixed])
    print('centre norm:', norm)
    if prime % 3 == 1:
        print('centre norm cubic character:', pow(norm, (prime-1)//3, prime))


if __name__ == "__main__":
    for data in CASES:
        verify(data)
