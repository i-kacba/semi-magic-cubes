"""Generate annihilator certificates for the eight fixed rectangle schedules."""

from itertools import combinations
from math import gcd
from pathlib import Path
import runpy
import sys

root = Path(__file__).parent
source = runpy.run_path(root / "WholeSquareArrangementMovingCubics.connected.py")
boxes, mixed = source["BOXES"], source["MIXED"]
cross, dot, cube = source["cross"], source["dot"], source["cube"]
unit = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]


def primitive(v):
    d = gcd(*v)
    if not d:
        return v
    sign = 1 if next(x for x in v if x) > 0 else -1
    return tuple(sign * x // d for x in v)


def annihilators(rays):
    possible = {primitive(cross(*rows)) for rows in combinations((*rays, *unit), 3)}
    return sorted(n for n in possible if any(n) and all(dot(n, r) == 0 for r in rays))


def menu(rays):
    normals = annihilators(rays)
    assert normals
    # The first annihilator bounds primitive numerator and denominator.
    def cost(n):
        coeffs = [x for x in (n[0], 3*n[1], 3*n[2], n[3]) if x]
        return abs(coeffs[0] * coeffs[-1])

    n = min(normals, key=cost)
    coeffs = [x for x in (n[0], 3*n[1], 3*n[2], n[3]) if x]
    matches = [(0, 1), (1, 0)]
    matches += [(a, b) for a in range(1, abs(coeffs[-1]) + 1)
                for b in range(-abs(coeffs[0]), abs(coeffs[0]) + 1)
                if b and gcd(a, b) == 1 and dot(n, cube(a, b)) == 0]
    # Record just the additional normals needed to discard spurious roots.
    result = []
    chosen = [n]
    for a, b in matches:
        p = cube(a, b)
        if all(dot(k, p) == 0 for k in normals):
            result.append(p)
        elif all(dot(k, p) == 0 for k in chosen):
            chosen.append(next(k for k in normals if dot(k, p)))
    assert set(result) == set(source["menu"](tuple(sorted(rays))))
    return tuple(chosen), result


def order_for(marked):
    # Resolve the forced pair tests before assigning unrelated cells.
    by_mask = {95: [1,2,3,6,0,4], 238: [1,3,2,6,5,7],
               239: [5,7,0,2,3,1,6]}
    mask = sum(1 << i for i in marked)
    if mask in by_mask:
        return by_mask[mask]
    known = set()
    seq = []
    while known != marked:
        i = max(marked - known, key=lambda i: sum(len(set(b) & known)**3
                for b in boxes if i in b and set(b) <= marked))
        seq.append(i)
        known.add(i)
    return seq


def steps_for(marked):
    known = set(marked)
    seq = []
    while len(known) < 9:
        missing, = missing_cells = next(tuple(i for i in b if i not in known)
            for b in boxes if sum(i in known for i in b) == 3)
        box = next(b for b in boxes if missing_cells == tuple(i for i in b if i not in known))
        seq.append((missing, *(i for i in box if i != missing)))
        known.add(missing)
    return seq


def generate(path):
    local = source["local_table"](source["local_mixed"](root / "WholeSquareArrangementCubicStationaryData.lean"))
    tags = {p: f".mixed {n}" for p, n in mixed.items()}
    hashes = dict(mixed)
    records, schedules = {}, []
    for marked in source["masks"](want_connected=True):
        order, steps = order_for(marked), steps_for(marked)
        schedules.append((sum(1 << i for i in marked), order, steps))
        p = [None] * 9

        def good(i):
            for b in boxes:
                if i not in b:
                    continue
                ms = [j for j, k in enumerate(b) if k in marked]
                if len(ms) == 2 and all(p[b[j]] is not None for j in ms):
                    pair = frozenset(mixed[p[b[j]]] for j in ms)
                    if pair not in (source["SUM_PAIRS"] if sum(ms) == 3 else source["DIFF_PAIRS"]):
                        return False
                if all(p[k] is not None for k in b) and not local(tuple(p[k] for k in b)):
                    return False
            return True

        def fill_pure(k):
            if k == len(steps):
                return
            i, a, b, c = steps[k]
            key = p[a], p[b], p[c]
            if key not in records:
                normals, choices = menu(key)
                records[key] = normals, choices
                for v in choices:
                    # The normalised first and last coordinates are cubes.
                    def root3(n):
                        a = 0
                        while a**3 < abs(n):
                            a += 1
                        assert a**3 == abs(n)
                        return a if n >= 0 else -a
                    a, b = root3(v[0]), root3(v[3])
                    tags[v] = f".pure ({a}) ({b})"
                    hashes[v] = 15 + 11*abs(a) + 5*abs(b) + (b < 0)
            for v in records[key][1]:
                p[i] = v
                if good(i):
                    fill_pure(k + 1)
            p[i] = None

        def fill_mixed(k):
            if k == len(order):
                fill_pure(0)
                return
            i = order[k]
            for v in mixed:
                p[i] = v
                if good(i):
                    fill_mixed(k + 1)
            p[i] = None

        fill_mixed(0)
    with path.open("w") as out:
        print("import WholeSquareArrangementMovingCensusCore", file=out)
        print("\n/-! Generated rectangle schedules and integer menu certificates. -/", file=out)
        print("\nnamespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus\n", file=out)
        print("def schedules : List Schedule := [", file=out)
        for mask, order, steps in schedules:
            print(f"  ⟨{mask},{order},{steps}⟩,", file=out)
        print("]\n\ndef records : MenuBuckets := [", file=out)
        buckets = [[] for _ in range(64)]
        for (a, b, c), (normals, choices) in sorted(records.items()):
            options = "[" + ", ".join(tags[v] for v in choices) + "]"
            i = (7*hashes[a] + 13*hashes[b] + 23*hashes[c]) % 64
            buckets[i].append(f"    ⟨({tags[a]}, {tags[b]}, {tags[c]}),{list(normals)},{options}⟩")
        for bucket in buckets:
            print("  [\n" + ",\n".join(bucket) + "\n  ],", file=out)
        print("]\nend OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus", file=out)
    print(f"{len(schedules)} schedules, {len(records)} annihilator records, {len(tags)} directions")


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
