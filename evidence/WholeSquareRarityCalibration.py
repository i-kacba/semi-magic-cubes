"""Count two closures of the same marked six-cell additive array."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from math import gcd
import json


CORE_LIMIT = 180
BANDS = (100, 250, 500, 700)
MODULI = (7, 9, 13)
RESIDUES = {m: {x**3 % m for x in range(m)} for m in MODULI}
LOCAL_DENSITY = 1.0
for modulus in MODULI:
    LOCAL_DENSITY *= len(RESIDUES[modulus]) / modulus


@dataclass(frozen=True)
class Mark:
    value: int
    partner: int
    content: int
    hit: bool
    locally_cube: bool
    weight: float


def cores():
    sums = defaultdict(list)
    for a, e in combinations(range(1, CORE_LIMIT + 1), 2):
        sums[a**3 + e**3].append((a, e))
    for a_e_pairs in sums.values():
        for (a, e), (b, d) in combinations(a_e_pairs, 2):
            assert a < b < d < e
            yield a, b, d, e


def marks(box, core, delta):
    roots = {r**3: r for r in range(1, box + 1)}
    core_values = {r**3 for r in core}
    for value, root in roots.items():
        partner = value + delta
        if partner > box**3 or value in core_values or partner in core_values:
            continue
        yield Mark(
            value, partner, gcd(root, *core), partner in roots,
            all(partner % m in RESIDUES[m] for m in MODULI),
            1 / (3 * partner ** (2 / 3)),
        )


def by_content(marks):
    groups = defaultdict(list)
    for mark in marks:
        groups[mark.content].append(mark)
    return groups


def moments(ms):
    return (len(ms), sum(m.locally_cube for m in ms), sum(m.weight for m in ms),
            sum(m.weight for m in ms if m.locally_cube) / LOCAL_DENSITY)


def pairs(box, core, primitive=False):
    a, b, d, e = core
    counts = [0] * 4
    exposure = [0.0] * 6
    if e > box:
        return counts, exposure
    D, H = b**3 - a**3, d**3 - a**3
    left = list(marks(box, core, H))
    right = list(marks(box, core, D))
    # Four distinct shifts index every cross-pair collision exactly once.
    right_by_value = {m.value: m for m in right}
    hits = []
    for m in left:
        for shift in (0, -D, H, H - D):
            n = right_by_value.get(m.value + shift)
            if n is not None and (not primitive or gcd(m.content, n.content) == 1):
                hits.append((m, n))
    for g, ms in by_content(left).items():
        for h, ns in by_content(right).items():
            if primitive and gcd(g, h) != 1:
                continue
            for i, mhit in enumerate((False, True)):
                for j, nhit in enumerate((False, True)):
                    counts[2 * i + j] += sum(m.hit == mhit for m in ms) * sum(
                        n.hit == nhit for n in ns)
            m0, ml, mw, mwl = moments(ms)
            n0, nl, nw, nwl = moments(ns)
            for j, term in enumerate((mw*n0, m0*nw, mw*nw, mwl*n0, m0*nwl, mwl*nwl)):
                exposure[j] += term
    for m, n in hits:
        counts[2 * m.hit + n.hit] -= 1
        mw, nw = m.weight, n.weight
        mwl = mw * m.locally_cube / LOCAL_DENSITY
        nwl = nw * n.locally_cube / LOCAL_DENSITY
        for j, term in enumerate((mw, nw, mw*nw, mwl, nwl, mwl*nwl)):
            exposure[j] -= term
    return counts, exposure


def joint_shapes(box, core):
    a, b, d, e = core
    D, H = b**3 - a**3, d**3 - a**3
    values = {r**3: r for r in range(1, box + 1)}
    for m in marks(box, core, H):
        if not m.hit:
            continue
        for n in marks(box, core, D):
            if not n.hit or len({m.value, m.partner, n.value, n.partner}) != 4:
                continue
            roots = (a, b, d, e, values[m.value], values[m.partner],
                     values[n.value], values[n.partner])
            yield {
                "core": core, "arms": roots[4:], "height": max(roots),
                "hole_order": [int(n.value > a**3) + int(n.value > d**3),
                               int(m.value > a**3) + int(m.value > b**3)],
                "gap_ratio": [D // gcd(D, H), H // gcd(D, H)],
                "six_content": gcd(m.content, n.content), "core_content": gcd(*core),
            }


def main():
    rectangles = sorted(cores())
    tally = {}
    for primitive in (False, True):
        previous = {core: ([0] * 4, [0.0] * 6) for core in rectangles}
        rows = []
        for box in BANDS:
            counts = [0] * 4
            exposure = [0.0] * 6
            within_core_expected = 0.0
            contributing_cores = Counter()
            for core in rectangles:
                current = pairs(box, core, primitive)
                diffs = [[x-y for x, y in zip(now, old)]
                         for now, old in zip(current, previous[core])]
                previous[core] = current
                for j, val in enumerate(diffs[0]):
                    counts[j] += val
                    contributing_cores[j] += int(val > 0)
                for j, val in enumerate(diffs[1]):
                    exposure[j] += val
                n00, n01, n10, n11 = diffs[0]
                if sum(diffs[0]):
                    within_core_expected += (n10+n11) * (n01+n11) / sum(diffs[0])
            rows.append({"upper": box, "cells_00_01_10_11": counts,
                         "contributing_cores": [contributing_cores[j] for j in range(4)],
                         "blind_A_B_AB_localA_localB_localAB": exposure,
                         "independent_at_empirical_core_margins_AB": within_core_expected})
        tally["primitive" if primitive else "all"] = rows
    tally["core_count"] = len(rectangles)
    tally["primitive_core_count"] = sum(gcd(*core) == 1 for core in rectangles)
    tally["joint_shapes"] = list(shape for core in rectangles if core[-1] <= BANDS[-1]
                                 for shape in joint_shapes(BANDS[-1], core))
    print(json.dumps(tally, indent=2))


if __name__ == "__main__":
    main()
