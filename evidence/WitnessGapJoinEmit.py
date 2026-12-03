#!/usr/bin/env python3
"""Emit bounded kernel checks from the saved R32 roster."""

import json
from pathlib import Path


PREFIX = "WitnessGapJoin"


def lean(value):
    if isinstance(value, tuple):
        return "⟨" + ",".join(map(lean, value)) + "⟩"
    if isinstance(value, list):
        return "[" + ",".join(map(lean, value)) + "]"
    return str(value)


def module(suffix, imports, items, names):
    file = Path(PREFIX + suffix + ".lean")
    file.write_text(
        "".join(f"import {PREFIX}{dep}\n" for dep in imports)
        + "\n/-! Kernel checks of saved consecutive cube differences. -/\n"
        + "\nnamespace OMA.WitnessGapJoin\n\n"
        + "\n\n".join(items)
        + "\n\nend OMA.WitnessGapJoin\n\n"
        + "".join(f"#print axioms OMA.WitnessGapJoin.{name}\n" for name in names)
    )
    print(PREFIX + suffix)


def decide(name, formula):
    return (
        "set_option maxHeartbeats 0 in\n"
        "set_option maxRecDepth 100000 in\n"
        f"theorem {name} : {formula} := by\n"
        "  decide +kernel"
    )


def emit():
    data = json.loads(Path(PREFIX + ".data.json").read_text())
    starts = list(range(1, 2049, 32))
    assert [b for b, _, _ in data["shards"]] == starts
    expected = [
        (counts[1], [(b, [tuple(p) for p in roots]) for b, roots in rows])
        for _, counts, rows in data["shards"]
    ]

    block_ids = []
    for i in range(0, len(starts), 4):
        names = [f"shard{k}" for k in range(i, i + 4)]
        items = [decide(name, f"scan {starts[k]} = {lean(expected[k])}")
                 for k, name in enumerate(names, i)]
        suffix = f"Block{i // 4}"
        block_ids.append(suffix)
        module(suffix, [""], items, names)

    calls = "[" + ",".join(f"scan {start}" for start in starts) + "]"
    rhs = "[" + ",\n  ".join(map(lean, expected)) + "]"
    joins = ",\n    ".join(",".join(f"shard{k}" for k in range(i, i + 8))
                           for i in range(0, len(starts), 8))
    items = [
        "def allScans : List (ℕ × Roster) := (List.range 64).map (fun i => scan (1 + 32*i))",
        "def checkpoint : List (ℕ × Roster) := " + rhs,
        "def catalog : Roster := checkpoint.flatMap Prod.snd",
        "theorem scans_exact : allScans=checkpoint := by\n"
        f"  change {calls} = checkpoint\n"
        f"  rw [{joins}]\n"
        "  rfl",
        decide("catalog_counts", "(checkpoint.map Prod.fst).sum=2102 ∧ catalog.length=52"),
        decide("triple_rosters", "triples catalog = "
               "[[(2,15),(9,16),(33,34)],[(17,54),(24,55),(225,226)],"
               "[(47,90),(66,97),(456,457)]]"),
        decide("joins_checked", "JoinCheck catalog"),
    ]
    module("Certificate", ["Scope", *block_ids], items,
           ["scans_exact", "catalog_counts", "triple_rosters", "joins_checked"])


if __name__ == "__main__":
    emit()
