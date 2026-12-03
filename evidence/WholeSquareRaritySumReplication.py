"""Replay archived S residue tests on eight visible roots only.

Arguments: archive directory, side grids.json, optional Lean certificate path.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path
import gzip
import json
import sys

PRIMES = (37, 67)
MODES = ("pooled", "zeros", "gaps", "visible", "all")
TRANSVERSALS = ((0, 5, 7), (1, 5, 6), (2, 3, 7), (2, 4, 6))


def cubes(roots):
    return tuple(r**3 for r in roots)


def masked_layout(values, level):
    a, b, c, d, e, f, g, h = values
    return (a + e == b + d and a + f == c + d and a + h == b + g
            and all(sum(values[i] for i in t) == level for t in TRANSVERSALS))


def orders(hole):
    visible = tuple(i for i in range(3) if i != hole)
    return (visible + (hole,), visible[::-1] + (hole,))


def canonical(roots):
    # The cell at index 8 never enters an image of a visible index.
    keys = []
    for rows, cols in product(orders(2), repeat=2):
        keys.append(tuple(roots[3 * rows[k // 3] + cols[k % 3]] for k in range(8)))
        keys.append(tuple(roots[3 * rows[k % 3] + cols[k // 3]] for k in range(8)))
    return min(keys)


def axes(values):
    def offsets(indices):
        a, b, c = sorted(values[i] for i in indices)
        return b - a, c - a
    return offsets((0, 3, 6)), offsets((0, 1, 2))


def shape(pair):
    g = gcd(*pair)
    assert g > 0
    return tuple(x // g for x in pair)


def valid(roots, level):
    return (len(set(roots)) == 8 and min(roots) > 0 and gcd(*roots) == 1
            and masked_layout(cubes(roots), level))


def reference(path):
    out = []
    for record in json.loads(path.read_text()):
        i, j = record["hole"]
        rows, cols = orders(i)[0], orders(j)[0]
        roots = tuple(record["roots"][rows[k // 3]][cols[k % 3]] for k in range(8))
        level = int(record["S"])
        assert valid(roots, level)
        out.append((roots, level))
    assert len(out) == len({canonical(r) for r, _ in out}) == 227
    return out


def archived(path):
    with gzip.open(path, "rt") as stream:
        for line in stream:
            band = json.loads(line)
            assert len(band["found"]) == band["completions"]["eight_cube"]
            for record in band["found"]:
                assert record["kind"] == "eight_cube"
                (_, u, v), (w, f, g), (z, h, k) = record["square_roots"]
                roots = (u, w, k, z, v, f, g, h)
                assert [u, v, w, z] == record["crossing"]
                assert 100_000 < max(u, v, w, z) <= 1_000_000
                level = int(record["S"])
                assert masked_layout(cubes(roots), level)
                scale = gcd(*roots)
                quotient, remainder = divmod(level, scale**3)
                assert remainder == 0
                yield canonical(tuple(x // scale for x in roots)), quotient


def bits(flags):
    return sum(int(flag) << i for i, flag in enumerate(flags))


def masks(values, level, p):
    zeros = bits(x == 0 for x in values)
    gaps = bits(x == y for indices in ((0, 1, 2), (0, 3, 6))
                for x, y in combinations((values[i] for i in indices), 2))
    visible = bits(x == level for x in values)
    opposite = (values[0] + values[4]) % p == 0
    return ((), (zeros,), (zeros, gaps), (zeros, gaps, visible),
            (zeros, gaps, visible, opposite))


def cube_set(p):
    return {pow(x, 3, p) for x in range(p)}


def model(p):
    allowed = cube_set(p)
    table = [defaultdict(lambda: [0, 0]) for _ in MODES]
    # Coordinates are A00,A01,A02,A10,A20. Normalize by a nonzero cube.
    for a, b, c, d, g in product(sorted(allowed), repeat=5):
        if (a or b or c or d or g) != 1:
            continue
        e, f, h = (b + d - a) % p, (c + d - a) % p, (b + g - a) % p
        if e not in allowed or f not in allowed or h not in allowed:
            continue
        values = (a, b, c, d, e, f, g, h)
        level = (c + e + g) % p
        for tab, mask in zip(table, masks(values, level, p)):
            tab[mask][int(level in allowed)] += 1
    return table


def readout(records, p, tables):
    allowed = cube_set(p)
    forecasts = [Fraction(0) for _ in MODES]
    pass_count = zero_count = informative = informative_passes = 0
    informative_prediction = Fraction(0)
    for roots, level in records:
        values = tuple(pow(r, 3, p) for r in roots)
        s = level % p
        flags = masks(values, s, p)
        passed = s in allowed
        pass_count += passed
        zero_count += s == 0
        for i, (tab, mask) in enumerate(zip(tables, flags)):
            no, yes = tab[mask]
            rate = Fraction(yes, no + yes)
            assert (yes if passed else no) > 0
            forecasts[i] += rate
        if flags[3][2] == 0:
            informative += 1
            informative_passes += passed
            informative_prediction += rate
    return dict(n=len(records), passes=pass_count, zero=zero_count,
                expected=dict(zip(MODES, map(float, forecasts))),
                expected_exact=dict(zip(MODES, map(str, forecasts))),
                no_visible_match=(informative, informative_passes, float(informative_prediction)))


def clusters(rows):
    # Join through either normalized axis shape or a common primitive taxicab sum.
    parents = list(range(len(rows)))

    def find(i):
        while parents[i] != i:
            parents[i] = parents[parents[i]]
            i = parents[i]
        return i

    seen = {}
    for i, (roots, _) in enumerate(rows):
        arms = tuple(roots[k] for k in (0, 1, 3, 4))
        scale = gcd(*arms)
        core_level = sum((roots[k] // scale)**3 for k in (0, 4))
        for key in [("sum", core_level), *(("axis", shape(p)) for p in axes(cubes(roots)))]:
            j = seen.setdefault(key, i)
            parents[find(i)] = find(j)

    groups = defaultdict(list)
    for i, row in enumerate(rows):
        groups[find(i)].append(row)
    return list(groups.values())


def joint(rows):
    counts = Counter(tuple(s % p in cube_set(p) for p in PRIMES) for _, s in rows)
    return [counts[a, b] for a, b in product((False, True), repeat=2)]


def report(archives, side_path):
    side = reference(side_path)
    seeds = {shape(tuple(map(int, line.split())))
             for line in (archives / "seeds-20000.txt").read_text().splitlines() if line.strip()}
    side_keys = {canonical(r) for r, _ in side}
    side_sets = {tuple(sorted(r)) for r, _ in side}
    side_axis = {}
    for row in side:
        side_axis.setdefault(axes(cubes(row[0]))[0], row)
    assert len(side_axis) == 216
    # A missing orientation cannot bypass the seed gate because both axes are tested.
    assert all(any(shape(p) in seeds for p in axes(cubes(r))) for r, _ in side)
    band_file = archives / "witness_fixed_sum.band_1e5_1e6.jsonl.gz"
    unique, appearances = {}, 0
    for roots, s in archived(band_file):
        assert unique.setdefault(roots, s) == s
        appearances += 1
    assert appearances == 83676
    rows = sorted(unique.items())
    assert len(rows) == 4306 and all(valid(r, s) for r, s in rows)
    outside = [(r, s) for r, s in rows if all(shape(p) not in seeds for p in axes(cubes(r)))]
    assert all(r not in side_keys and tuple(sorted(r)) not in side_sets for r, _ in outside)
    families = clusters(outside)
    family_heads = sorted(min(group) for group in families)
    eligible = set(outside)
    separated = [row for group in clusters(rows) if all(row in eligible for row in group)
                 for row in group]
    multisets = {}
    for row in outside:
        multisets.setdefault(tuple(sorted(row[0])), row)
    print(json.dumps(dict(band_appearances=appearances, band_orbits=len(rows),
                          overlap_orbits=sum(r in side_keys for r, _ in rows),
                          overlap_visible_sets=sum(tuple(sorted(r)) in side_sets for r, _ in rows),
                          normalized_seed_axes=len(seeds), independent_orbits=len(outside),
                          independent_visible_sets=len(multisets),
                          family_separated_orbits=len(separated),
                          family_size_histogram=sorted(Counter(map(len, families)).items()),
                          joint_order="fail/fail fail/pass pass/fail pass/pass",
                          side_joint=joint(side), independent_joint=joint(outside),
                          families_joint=joint(family_heads)), sort_keys=True))
    for p in PRIMES:
        table = model(p)
        print(json.dumps(dict(p=p, normalized_base=len_total(table[0]),
                              strata=dict(zip(MODES, map(len, table))))))
        for label, sample in (("side", side), ("side_P", list(side_axis.values())),
                              ("band_all", rows), ("outside", outside),
                              ("one_per_family", family_heads), ("family_separated", separated)):
            print(json.dumps(dict(p=p, sample=label, **readout(sample, p, table))))
        family_residuals = []
        for group in families:
            m = readout(group, p, table)
            family_residuals.append((m["passes"] - m["expected"]["gaps"]) / m["n"])
        print(json.dumps(dict(p=p, equal_family_weight_gaps_residual=
                              sum(family_residuals) / len(family_residuals))))
    return side, rows, outside, family_heads


def len_total(table):
    return sum(sum(pair) for pair in table.values())


def certificate(path, side, band, outside, heads):
    """Write the same visible inputs to small kernel-checked Lean blocks."""
    allowed = [cube_set(p) for p in PRIMES]
    ready = set(outside)
    representatives = set(heads)
    axes_seen = set()
    side_tags = []
    for roots, level in side:
        primary = axes(cubes(roots))[0]
        side_tags.append((roots, level, 0 if primary in axes_seen else 2))
        axes_seen.add(primary)
    band_tags = [(r, s, 2 if (r, s) in representatives else int((r, s) in ready))
                 for r, s in band]

    def tally(rows):
        counts = []
        for cutoff in range(3):
            sums = [s for _, s, tag in rows if tag >= cutoff]
            flags = [tuple(s % p in a for p, a in zip(PRIMES, allowed)) for s in sums]
            counts += [len(sums), *(sum(x[i] for x in flags) for i in range(2)),
                       *(sum(s % p == 0 for s in sums) for p in PRIMES), sum(all(x) for x in flags)]
        return str(counts)

    with path.open("w") as out:
        def line(s=""):
            print(s, file=out)

        line("import WholeSquareRaritySumReplication")
        line()
        line("namespace OMA.SemiMagicCubes.WholeSquareRaritySumReplication")
        line("set_option maxHeartbeats 0")
        line("set_option maxRecDepth 8192")
        line()
        for label, rows in (("reference", side_tags), ("band", band_tags)):
            names = []
            for i in range(0, len(rows), 64):
                group = rows[i:i + 64]
                name = f"{label}{i // 64:03}"
                names.append(name)
                line(f"private def {name} : List Row := [")
                for j, (roots, level, tag) in enumerate(group):
                    fields = ", ".join(map(str, (*roots, level, tag)))
                    line(f"  ⟨{fields}⟩" + ("," if j + 1 < len(group) else ""))
                line("]")
                line(f"private theorem {name}_valid : checkedMask {name} = true := by")
                line("  decide +kernel")
                line(f"private theorem {name}_count : taggedReport {name} = {tally(group)} := by")
                line("  decide +kernel")
                line()
            line(f"def {label}Blocks : List (List Row) := [")
            for i in range(0, len(names), 8):
                line("  " + ", ".join(names[i:i + 8]) + ("," if i + 8 < len(names) else ""))
            line("]")
            line(f"theorem {label}_coverage : ({label}Blocks.all checkedMask) = true := by")
            line(f"  simp only [{label}Blocks, List.all_cons, List.all_nil, Bool.true_and,")
            line("    " + ",\n    ".join(", ".join(n + "_valid" for n in names[i:i + 5])
                                              for i in range(0, len(names), 5)) + "]")
            line(f"theorem {label}_counts : mergeReports ({label}Blocks.map taggedReport) =")
            line(f"    {tally(rows)} := by")
            line(f"  simp only [{label}Blocks, List.map_cons, List.map_nil,")
            line("    " + ",\n    ".join(", ".join(n + "_count" for n in names[i:i + 5])
                                              for i in range(0, len(names), 5)) + "]")
            line("  decide +kernel")
            line(f"#print axioms {label}_coverage")
            line(f"#print axioms {label}_counts")
            line()
        line("end OMA.SemiMagicCubes.WholeSquareRaritySumReplication")


if __name__ == "__main__":
    inputs = report(Path(sys.argv[1]), Path(sys.argv[2]))
    if len(sys.argv) > 3:
        certificate(Path(sys.argv[3]), *inputs)
