"""Certify a full Mordell--Weil basis for the rank-five large cover."""

from fractions import Fraction
from math import gcd, isqrt, prod

from large_cover_points import K, KNOWN, PRIMES
from modular_sieve import add
from rank_one_sieve import scale
from rank_two_sieve import finite_points, reduce


BASIS = tuple(tuple(map(Fraction, point)) for point in (
    *KNOWN, ("-1805661859560/11449", "1717494477028247996/1225043"),
))
TORSION = (Fraction(0), Fraction(4 * K))


def quotient(group, q, prime):
    coordinates = {scale(point, q, prime): () for point in group}
    while len(coordinates) < len(group):
        point = next(point for point in group if point not in coordinates)
        pieces = [(j, scale(point, j, prime)) for j in range(q)]
        coordinates = {add(existing, step, prime): (*row, j)
                       for j, step in pieces for existing, row in coordinates.items()}
    return coordinates


def insert_row(rows, vector, q):
    vector = list(vector)
    for pivot, term in enumerate(vector):
        if term == 0:
            continue
        if pivot not in rows:
            inverse = pow(term, -1, q)
            rows[pivot] = [entry * inverse % q for entry in vector]
            return
        vector = [(entry - term * reducer) % q for entry, reducer in zip(vector, rows[pivot])]


def certify(groups, q):
    points = (*BASIS, TORSION) if q == 3 else BASIS
    rows = {}
    for p, group in groups.items():
        if len(group) % q:
            continue
        coordinates = quotient(group, q, p)
        for row in zip(*(coordinates[reduce(point, p)] for point in points)):
            insert_row(rows, row, q)
        if len(rows) == len(points):
            return p
    return None


def height_bounds():
    # Voutier--Yabuta, Lemma 4.1 and Theorems 1.2(c), 1.3.
    assert prod(PRIMES) == K and len(set(PRIMES)) == len(PRIMES)
    assert all(p > 3 and all(p % d for d in range(2, isqrt(p) + 1)) for p in PRIMES)
    b = 16 * K**2
    log2_lower, log2_upper = Fraction(693, 1000), Fraction(694, 1000)
    log3_upper = Fraction(1099, 1000)
    log_b_lower = (b.bit_length() - 1) * log2_lower
    log_b_upper = b.bit_length() * log2_upper
    lower = log_b_lower / 18 - log2_upper / 3 - log3_upper / 6 - Fraction(4, 1000)
    assert b > 76**3 and lower > 0
    upper = []
    for point in BASIS:
        for _ in range(4):
            point = add(point, point)
        x, _ = point
        bits = max(abs(x.numerator), x.denominator).bit_length()
        upper.append((bits * log2_upper / 2 + log_b_upper / 6
                      + log2_upper / 3 + Fraction(8, 1000)) / 256)

    return lower, upper


def main():
    assert all(y**2 == x**3 + 16*K**2 for x,y in (*BASIS, TORSION))
    groups = {p: finite_points(K, p) for p in range(5, 1500)
              if 6*K % p and all(p % d for d in range(2, isqrt(p) + 1))}
    assert gcd(*(len(group) for group in groups.values())) == 3
    lower, upper = height_bounds()
    # Hadamard for the subgroup, Hermite gamma_5^5 = 8 for the full lattice.
    bound = 8 * prod(upper) / lower**5
    max_index = isqrt((bound.numerator - 1) // bound.denominator)
    print("index squared is below", (bound.numerator // bound.denominator) + 1)
    print("maximum index", max_index)
    for q in range(2, max_index + 1):
        if any(q % d == 0 for d in range(2, isqrt(q) + 1)):
            continue
        witness = certify(groups, q)
        assert witness is not None, f"no saturation certificate at {q}"
        print(q, "index exclusion verified at", witness)
    print("index 1, given the rank upper bound of five")


if __name__ == "__main__":
    main()
