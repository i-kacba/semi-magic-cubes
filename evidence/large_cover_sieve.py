"""Exact projected Mordell--Weil sieve for the rank-five fixed-gap cover."""

import argparse
from itertools import product
from math import gcd, isqrt, lcm

import numpy as np

from large_cover_points import K
from large_cover_saturation import BASIS, TORSION, certify
from modular_sieve import add
from rank_one_sieve import P, Q, cyclic_subgroup, root_ratios, scale
from rank_two_sieve import allowed, finite_points, reduce
from zeta_descent import factor_int


COEFFICIENTS = (152551, 8575441, 1090999)


def exponent(group, prime):
    n = len(group)
    factors = tuple(factor_int(n))
    result = 1
    for point in group:
        if result == n:
            break
        if scale(point, result, prime) is None:
            continue
        order = n
        for p in factors:
            while order % p == 0 and scale(point, order // p, prime) is None:
                order //= p
        result = lcm(result, order)
    return result


def local_data(groups):
    local = []
    for prime, group in groups.items():
        if P * Q * (Q - P) % prime == 0:
            continue
        ratios, cubes = root_ratios(prime)
        permitted = [pt for pt in group if allowed(pt, K, COEFFICIENTS, prime, ratios, cubes)]
        generators = tuple(reduce(pt, prime) for pt in (*BASIS, TORSION))
        local.append((prime, exponent(group, prime), group, permitted, generators))
    return local


def projected_conditions(local, modulus):
    conditions = []
    for prime, group_exponent, group, permitted, generators in local:
        multiplier = group_exponent // gcd(group_exponent, modulus)
        image = {scale(pt, multiplier, prime) for pt in group}
        acceptable = {scale(pt, multiplier, prime) for pt in permitted}
        if image == acceptable:
            continue
        states = [None, *sorted(image - {None})]
        indices = {point: i for i, point in enumerate(states)}
        transitions = []
        for generator in generators:
            projected = scale(generator, multiplier, prime)
            shifts = cyclic_subgroup(projected, prime)
            transitions.append(np.array([[indices[add(pt, shift, prime)] for pt in states]
                                         for shift in shifts], dtype=np.int32))
        mask = np.array([pt in acceptable for pt in states], dtype=bool)
        conditions.append((len(acceptable) / len(image), prime, transitions, mask))
    return sorted(conditions, key=lambda condition: condition[:2])


def state_indices(rows, transitions):
    index = np.zeros(len(rows), dtype=np.int32)
    for column, table in zip(rows.T, transitions):
        index = table[column % len(table), index]
    return index


def apply_conditions(rows, conditions):
    for _, _, transitions, allowed_states in conditions:
        rows = rows[allowed_states[state_indices(rows, transitions)]]
        if not len(rows):
            break
    return rows


def sieve(local, targets, limit):
    current = 1
    rows = np.array([(0, 0, 0, 0, 0, t) for t in range(3)], dtype=np.int32)
    for modulus in targets:
        assert modulus % current == 0
        size = (modulus // current)**5
        expansion = size * len(rows)
        if expansion > limit:
            print("skip modulus", modulus, "would expand", expansion, flush=True)
            break
        offsets = np.array(list(product(range(0, modulus, current), repeat=5)), dtype=np.int32)
        conditions = projected_conditions(local, modulus)
        step = max(1, 200_000 // size)
        output = []
        for i in range(0, len(rows), step):
            block = rows[i:i + step]
            lifted = np.repeat(block, size, axis=0)
            lifted[:, :5] += np.tile(offsets, (len(block), 1))
            output.append(apply_conditions(lifted, conditions))
        rows = np.concatenate(output)
        current = modulus
        print("modulus", modulus, "expanded", expansion, "constraints", len(conditions),
              "survivors by torsion", np.bincount(rows[:, 5], minlength=3).tolist(), flush=True)
        if not len(rows):
            break
    return current, rows


def extension_masks(local, modulus, rows, factor):
    shifts = np.array(list(product(range(0, modulus * factor, modulus), repeat=5)), dtype=np.int32)
    bitsets = [(1 << len(shifts)) - 1] * len(rows)
    for _, prime, transitions, allowed_states in projected_conditions(local, modulus * factor):
        if all(modulus % len(table) == 0 for table in transitions[:5]):
            continue
        nonempty = [i for i, bits in enumerate(bitsets) if bits]
        if not len(nonempty):
            break
        bases = state_indices(rows[nonempty], transitions)
        states, position = np.unique(bases, return_inverse=True)
        index = np.broadcast_to(states, (len(shifts), len(states)))
        for column, table in zip(shifts.T, transitions[:5]):
            index = table[(column % len(table))[:, None], index]
        packed = np.packbits(allowed_states[index].T, axis=1, bitorder='little')
        masks = [int.from_bytes(row, 'little') for row in packed]
        for i, j in zip(nonempty, position):
            bitsets[i] &= masks[j]
        count = sum(bool(bits) for bits in bitsets)
        if count < len(nonempty):
            print('extension', modulus * factor, 'prime', prime, 'base survivors', count, flush=True)
    return bitsets


def join_five_seven(local, modulus, rows):
    masks = (extension_masks(local, modulus, rows, q) for q in (5, 7))
    tables = [np.array(list(product(range(q), repeat=5)), dtype=np.int32) for q in (5, 7)]
    combined_modulus = 35 * modulus
    conditions = projected_conditions(local, combined_modulus)

    def offsets(bits, table):
        positions = []
        while bits:
            low = bits & -bits
            positions.append(low.bit_length() - 1)
            bits ^= low
        return table[positions]

    output = []
    combined = 0
    for row, five, seven in zip(rows, *masks):
        first, second = offsets(five, tables[0]), offsets(seven, tables[1])
        combined += len(first) * len(second)
        for u in first:
            increments = u + 5 * ((second - u) * 3 % 7)
            candidates = np.repeat(row[None, :], len(second), axis=0)
            candidates[:, :5] += modulus * increments
            output.append(apply_conditions(candidates, conditions))
    print('joined modulus', combined_modulus, 'combined extensions', combined, flush=True)
    return combined_modulus, np.concatenate(output) if output else rows[:0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moduli", type=int, nargs="*", default=[6, 12, 36, 72, 216])
    parser.add_argument("--limit", type=int, default=6_000_000)
    parser.add_argument("--extensions", type=int, nargs="*", choices=(2, 3, 5, 7), default=[])
    parser.add_argument("--join-five-seven", action="store_true")
    args = parser.parse_args()
    groups = {prime: finite_points(K, prime) for prime in range(5, 1500)
              if 6*K % prime and all(prime % d for d in range(2, isqrt(prime) + 1))}
    assert gcd(*(len(group) for group in groups.values())) == 3
    extension_primes = set(args.extensions) | ({5, 7} if args.join_five_seven else set())
    for q in sorted({q for m in args.moduli for q in factor_int(m)} | extension_primes):
        witness = certify(groups, q)
        if witness is None:
            raise ValueError(f"index coprimality unproved at {q}")
        print("index exclusion", q, witness, flush=True)
    local = local_data(groups)
    modulus, rows = sieve(local, args.moduli, args.limit)
    for factor in args.extensions:
        rows = rows[[bool(bits) for bits in extension_masks(local, modulus, rows, factor)]]
        if not len(rows):
            break
    if len(rows) and args.join_five_seven:
        modulus, rows = join_five_seven(local, modulus, rows)
    if 0 < len(rows) <= 100:
        print('final classes', rows.tolist())
    print("final modulus and survivors", (modulus, len(rows)))


if __name__ == "__main__":
    main()
