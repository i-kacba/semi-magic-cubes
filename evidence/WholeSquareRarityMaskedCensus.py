"""Audit the fixed masked cohort using only eight displayed positions."""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from itertools import combinations
from math import gcd
import json
import sys


CORE_CAP = 180
ARM_CAP = 700
CUBES = [n**3 for n in range(ARM_CAP + 2)]


def cores(core_cap):
    by_sum = defaultdict(list)
    for a, e in combinations(range(1, core_cap + 1), 2):
        by_sum[CUBES[a] + CUBES[e]].append((a, e))
    return sorted(
        (a, b, d, e)
        for group in by_sum.values()
        for (a, e), (b, d) in combinations(group, 2)
        if a < b < d < e
    )


def apart(m, n):
    """Oriented unit spacing of the nonnegative real cube roots."""
    return n > m and (n - m - 1)**3 >= 27 * m * n


def first(a, predicate):
    lo, hi = 0, len(a)
    while lo < hi:
        mid = (lo + hi) // 2
        if predicate(a[mid]):
            hi = mid
        else:
            lo = mid + 1
    return lo


def arms(core, right, cap, hits_only=False, divisor=1):
    a, b, d, e = core
    above = d if right else b
    gap = CUBES[b if right else d] - CUBES[a]
    cubed = set(CUBES[1:cap + 1])
    out = []
    for x in range(above + 1, cap + 1):
        m, n = CUBES[x], CUBES[x] + gap
        if (
            x not in core
            and CUBES[e + 1] <= n <= CUBES[cap]
            and CUBES[x + 1] <= n
            and gcd(x, divisor) == 1
            and (not hits_only or n in cubed)
        ):
            out.append((m, n, n in cubed, gcd(x, *core)))
    return out


def count_at(rights, m, n):
    lo_face = first(rights, lambda t: 4*t[1] > n)
    hi_face = first(rights, lambda t: 4*n <= t[1])
    bad = []
    for mark in (m, n):
        for j in (0, 1):
            lo = first(rights, lambda t: not apart(t[j], mark))
            hi = first(rights, lambda t: apart(mark, t[j]))
            assert lo <= hi
            bad.append((lo, hi))
    counts = []
    for lo, hi in ((hi_face, len(rights)), (0, lo_face), (lo_face, hi_face)):
        available = [(lo, hi)]
        for a, b in bad:
            available = [
                (l, r)
                for x, y in available
                for l, r in ((x, min(y, a)), (max(x, b), y))
                if l < r
            ]
        counts.append(sum(y-x for x, y in available))
    return counts


def count_core(core, cap):
    totals = [[0, 0, 0] for _ in range(3)]
    groups = {}
    for m, n, hit, divisor in arms(core, False, cap):
        if divisor not in groups:
            groups[divisor] = (
                arms(core, True, cap, divisor=divisor),
                arms(core, True, cap, hits_only=True, divisor=divisor),
            )
        right, hit_right = groups[divisor]
        at = count_at(right, m, n)
        ah = count_at(hit_right, m, n)
        for i in range(3):
            totals[i][0] += at[i]
            totals[i][1] += at[i] if hit else ah[i]
            totals[i][2] += ah[i] if hit else 0
    return totals


def emit_lean(rows, cap, core_cap):
    print("""import WholeSquareRarityMaskedCensus

/-! Kernel arithmetic checks for the fixed cap. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus

set_option maxHeartbeats 0
set_option maxRecDepth 100000""")
    groups = []
    for first in range(0, len(rows), 4):
        name = f"b{len(groups)}"
        groups.append(name)
        block = rows[first:first + 4]
        members = ", ".join("⟨" + ",".join(map(str, k)) + "⟩" for k, _ in block)
        print(f"\nprivate def {name} : List Core := [{members}]")
        for region, label in enumerate(("row", "column", "interior")):
            nums = ",".join(str(sum(row[1][region][j] for row in block)) for j in range(3))
            print(f"private theorem {name}_{label} : countList {cap} {name} .{label}"
                  f" = ⟨{nums}⟩ := by decide +kernel")
    names = " ++ ".join(groups)
    print(f"\nprivate def roster : List Core := {names}")
    print(f"""
private theorem roster_nodup : roster.Nodup := by decide +kernel

private theorem roster_same_set : (cores {core_cap}).toFinset = roster.toFinset := by
  decide +kernel

private theorem roster_perm : (cores {core_cap}).Perm roster := by
  apply (List.perm_ext_iff_of_nodup (core_no_duplicates {core_cap}) roster_nodup).mpr
  intro k
  simpa only [List.mem_toFinset] using
    (congrArg (fun s : Finset Core => k ∈ s) roster_same_set).to_iff

private theorem transfer (B : ℕ) (s : Region) :
    countList B (cores {core_cap}) s = countList B roster s :=
  tally_perm (roster_perm.map _)""")
    for region, label in enumerate(("row", "column", "interior")):
        nums = ",".join(str(sum(row[1][region][j] for row in rows)) for j in range(3))
        terms = ", ".join(f"{n}_{label}" for n in groups)
        print(f"""
theorem small_exact_{label} : scanList {cap} (cores {core_cap}) .{label} = ⟨{nums}⟩ := by
  rw [← count_exact (by decide : {cap} ≤ 700), transfer]
  simp only [roster, count_append, {terms}] <;> decide +kernel

#print axioms small_exact_{label}""")
    print("\nend OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus")


def main():
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else ARM_CAP
    core_cap = int(sys.argv[2]) if len(sys.argv) > 2 else CORE_CAP
    if not (1 <= cap <= ARM_CAP and 1 <= core_cap <= CORE_CAP):
        raise ValueError("caps must stay within the original box")
    cs = cores(core_cap)
    if core_cap == CORE_CAP:
        assert len(cs) == 118
    rows = [(c, count_core(c, cap)) for c in cs]
    if sys.argv[3:] == ["--lean"]:
        emit_lean(rows, cap, core_cap)
        return
    total = [
        [sum(row[1][r][j] for row in rows) for j in range(3)] for r in range(3)
    ]
    print(json.dumps({"cap": cap, "core_cap": core_cap, "order": ["row", "column", "interior"],
                      "counts": total, "per_core": rows}, separators=(",", ":")))


if __name__ == "__main__":
    main()
