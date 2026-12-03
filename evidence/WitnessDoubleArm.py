#!/usr/bin/env python3
"""Complete new R47 rectangles by joining two mixed-double arm orbits."""

from collections import Counter
from itertools import permutations, product
import json
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import cube_root, integral
from WitnessGapJoin import square
from WitnessMixedDoubles import add_finite, doubled, rank_mark, signed
from WitnessRationalSupport import witness
from WitnessReverseHole import r47_strips


OLD_HEIGHT = 23_779_889
PRIMES = (31, 61, 73, 97, 7, 13, 19, 37, 43)
CUBES = {p: {r**3 % p for r in range(p)} for p in PRIMES}


def mix_points(pairs, old):
    out = set()
    for p, q in pairs:
        pp = doubled(p)
        for qq in signed(q):
            result = qq if pp is None else add_finite(pp, qq)
            out.update(r for r in signed(result) if min(r) > 0 and r not in old)
    return out


def chart(top, lower, index):
    i, j = sorted((index, 2), key=top.__getitem__)
    a, b, d, e = top[i], top[j], lower[i], lower[j]
    if max((b/a).denominator, (e/a).denominator) <= OLD_HEIGHT:
        return
    assert a**3 + e**3 == b**3 + d**3
    columns = tuple(zip(lower, top))
    rows = (b, a), (e, d)
    hp = mix_points(permutations(rows, 2), rows)
    vp = mix_points((p for p in permutations(columns, 2) if columns[2] in p), columns)
    return (a, b, d, e), hp, vp


def residues(value):
    return tuple(
        value.numerator * pow(value.denominator, -1, p) % p
        if value.denominator % p else None
        for p in PRIMES
    )


def main():
    stats = Counter()
    seen = set()
    retained = None
    for gap, top, lower, prior, _ in r47_strips():
        stats['strips'] += 1
        for index in (0, 1):
            attempt = chart(top, lower, index)
            if attempt is None:
                continue
            stats['charts'] += 1
            (a, b, d, e), hp, vp = attempt
            stats['bottom_points'] += len(hp)
            stats['right_points'] += len(vp)
            stats['pairs'] += len(hp) * len(vp)
            for i, h in hp:
                assert i**3 - h**3 == b**3 - a**3
            for f, c in vp:
                assert f**3 - c**3 == d**3 - a**3
            offsets = {c: residues(c**3 - a**3) for _, c in vp}
            starts = {h: residues(h**3) for _, h in hp}
            for (i, h), (f, c) in product(sorted(hp), sorted(vp)):
                roots = (a, b, c, d, e, f, h, i)
                ninth = h**3 + c**3 - a**3
                if len(set(roots)) != 8 or ninth <= 0 or ninth in {q**3 for q in roots}:
                    continue
                stats['positive_distinct'] += 1
                check = [None if x is None or y is None else (x+y) % p
                         for p, x, y in zip(PRIMES, starts[h], offsets[c])]
                if all(v is None or v in CUBES[p] for p, v in zip(PRIMES, check)):
                    stats['sieve_survivors'] += 1
                    z = cube_root(ninth)
                    if z is not None:
                        witness(square(((a, b, c), (d, e, f), (h, i, z))))
                if all(v in CUBES[p] for p, v in zip(PRIMES[:4], check[:4])):
                    stats['legacy_prime_passes'] += 1
                    normalized = integral(roots)
                    if retained is None or max(normalized) < retained[0]:
                        assert cube_root(ninth) is None
                        rank = rank_mark(gap, list(zip(lower, top)))
                        retained = (max(normalized), dict(
                            top=list(map(str, top)), lower=list(map(str, lower)), index=index,
                            prior=list(map(str, prior)), gap=gap, rank=rank,
                            bottom=list(map(str, (i, h))), right=list(map(str, (f, c))),
                            ninth=str(ninth), residues=check))
            seen.add(tuple(x/a for x in (b, d, e)))
    print(json.dumps(dict(stats=stats, distinct_anchors=len(seen),
                          sample=retained[1] if retained else None)), flush=True)


if __name__ == '__main__':
    set_int_max_str_digits(0)
    main()

