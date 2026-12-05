#!/usr/bin/env python3
"""Find additional secant quadrics implied by constant-coefficient identities."""
from fractions import Fraction
from itertools import product
import re

from strata import TYPES, representatives, secant


def quadric_vector(gap, token):
    factors = re.findall(r'\((x..)([-+])(x..)\)', secant(gap, token))
    terms = {}
    for pair, sign in ((factors[:2], 1), (factors[2:], -1)):
        (x, sx, y), (a, sa, b) = pair
        for (u, s), (v, t) in product(
            ((x, 1), (y, int(sx + '1'))), ((a, 1), (b, int(sa + '1')))
        ):
            monomial = tuple(sorted((u, v)))
            terms[monomial] = terms.get(monomial, 0) + sign*s*t
    return {m: Fraction(c) for m, c in terms.items() if c}


VECTORS = {(gap, t): quadric_vector(gap, t) for gap, t in product(range(6), TYPES)}


def reduce(v, basis):
    v = v.copy()
    for pivot, row in basis:
        factor = v.get(pivot, 0)
        if factor:
            for monomial, coefficient in row.items():
                v[monomial] = v.get(monomial, 0) - factor*coefficient
                if v[monomial] == 0:
                    del v[monomial]
    return v


def linear_closure(word):
    basis = []
    for gap, t in enumerate(word):
        if t == '.':
            continue
        row = reduce(VECTORS[gap, t], basis)
        if row:
            pivot = min(row)
            basis.append((pivot, {m: c/row[pivot] for m, c in row.items()}))
    return tuple((gap, t) for (gap, t), vec in VECTORS.items() if not reduce(vec, basis))


def main():
    for k in range(3, 7):
        print(f"{k} selected gaps")
        for w, _ in sorted(representatives(k)):
            added = tuple((g, t) for g, t in linear_closure(w) if w[g] != t)
            if added:
                print(w, added)


if __name__ == "__main__":
    main()
