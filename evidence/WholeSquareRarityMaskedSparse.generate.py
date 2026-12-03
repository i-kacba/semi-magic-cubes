"""Generate masked-union proof chunks from the archived two visible arm labels."""
from pathlib import Path
import ast
import re
import sys
from math import gcd

from WholeSquareRarityMaskedCensus import ARM_CAP, arms, apart

PAIR = r"⟨(\d+),\[([^\]]*)\],\[([^\]]*)\]⟩"
ENTRY = re.compile(r"^\s*⟨⟨(\d+),(\d+),(\d+),(\d+)⟩," + PAIR + r"," + PAIR)
NAMESPACE = "OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus.Sparse"


def entries(path):
    out = []
    for line in Path(path).read_text().splitlines():
        m = ENTRY.match(line)
        if m:
            core = tuple(map(int, m.groups()[:4]))
            vertical = m.group(0).split("⟩,", 1)[1]
            data = "⟨⟨" + ",".join(map(str, core)) + "⟩," + vertical + "⟩"
            out.append((core, data, ast.literal_eval(f"[{m[7]}]"),
                        ast.literal_eval(f"[{m[10]}]")))
    assert len(out) == 118
    return out


def count_visible(entry):
    core, _, ar, br = entry
    ah = {x**3 for y, x in ar if y <= ARM_CAP}
    bh = {x**3 for y, x in br if y <= ARM_CAP}
    left = arms(core, False, ARM_CAP)
    right = arms(core, True, ARM_CAP)
    left_hit = [x for x in left if x[0] in ah]
    right_hit = [y for y in right if y[0] in bh]
    left_fail = [x for x in left if x[0] not in ah]
    out = [0, 0]
    for ls, rs in ((left_hit, right), (left_fail, right_hit)):
        for c, t, _, g in ls:
            for d, u, _, j in rs:
                if gcd(g, j) != 1:
                    continue
                if 4*t <= u:
                    side = 0
                elif 4*u <= t:
                    side = 1
                else:
                    continue
                if all(apart(a, b) or apart(b, a) for a in (c, t) for b in (d, u)):
                    out[side] += 1
    return tuple(out)


def write_chunk(dst, group, block):
    totals = list(map(sum, zip(*(count_visible(e) for e in block))))
    fields = "\n".join(f"  {data}{',' if i+1<len(block) else ''}"
                       for i, (_, data, _, _) in enumerate(block))
    source = f"""import WholeSquareRarityMaskedSparse

namespace {NAMESPACE}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def part{group} : List Entry := [
{fields}
]

theorem part{group}_checked : part{group}.all Entry.checked = true := by decide +kernel
theorem part{group}_row : unionList 700 part{group} .row = {totals[0]} := by decide +kernel
theorem part{group}_column : unionList 700 part{group} .column = {totals[1]} := by decide +kernel

#print axioms part{group}_checked
#print axioms part{group}_row
#print axioms part{group}_column

end {NAMESPACE}
"""
    (dst / f"WholeSquareRarityMaskedSparse{group}.lean").write_text(source)
    return totals


def main():
    old, directory, *selected = sys.argv[1:]
    dst = Path(directory)
    source = entries(old)
    # Spread the largest cores across separately compiled checkpoints.
    groups = [("A", source[0::3])]
    for label, remainder in (("B", 1), ("C", 2)):
        groups.extend((f"{label}{i+1}", source[remainder::3][i::3]) for i in range(3))
    for label, block in groups:
        if not selected or label in selected:
            totals = write_chunk(dst, label, block)
            print(label, totals)


if __name__ == "__main__":
    main()
