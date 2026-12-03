"""Upper-bound the two descent images for fourth-power classes supported on 2, 3."""
from itertools import product


def fourth_power_free(coefficient):
    for prime in (2, 3):
        while coefficient % prime**4 == 0:
            coefficient //= prime**4
    return coefficient


def local_data(prime, modulus):
    squares = {u**2 % modulus for u in range(modulus)}
    fourths = {(u**4 % modulus, u % prime != 0) for u in range(modulus)}
    primitive = [(u, v) for (u, unit_u), (v, unit_v) in product(fourths, repeat=2)
                 if unit_u or unit_v]
    return modulus, squares, primitive


places = [local_data(2, 256), local_data(3, 243)]


def descent_classes(coefficient):
    """Necessary real and modular conditions on the signed squarefree divisor."""
    coefficient = fourth_power_free(coefficient)
    possible = []
    for divisor in (1, -1, 2, -2, 3, -3, 6, -6):
        if coefficient % divisor or (coefficient > 0 and divisor < 0):
            continue
        other = coefficient // divisor
        if all(any((divisor*u + other*v) % mod in squares for u, v in pairs)
               for mod, squares, pairs in places):
            possible.append(divisor)
    return possible


if __name__ == "__main__":
    excluded = []
    for twist in sorted(2**i * 3**j for i, j in product(range(4), repeat=2)):
        left = descent_classes(-108 * twist)
        right = descent_classes(432 * twist)
        print(twist, left, right)
        if len(left) * len(right) < 8:
            excluded.append(twist)
    assert excluded == [1, 2, 3, 4, 6, 12, 18, 36, 108, 216]
    print("Rank zero:", excluded)
