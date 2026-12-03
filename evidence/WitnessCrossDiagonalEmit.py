#!/usr/bin/env python3
"""Emit one bounded Lean certificate per R27 intersection."""

import json
from pathlib import Path


def emit():
    rows = (json.loads(row) for row in Path("WitnessCrossDiagonal.search.jsonl")
            .read_text().splitlines() if row.startswith("{"))
    for row in rows:
        seed, i = row["seed"], row["block"]
        assert row["placements"] == 4 and row["controls"] == []
        assert row["one_cube"] == row["two_cubes"] == 0
        module = f"WitnessCrossDiagonal{seed.capitalize()}{i}"
        theorem = f"{seed}{i}_checked"
        counts = ",".join(str(row[name]) for name in ("points", "positive", "open")) + ",0"
        target = f"block {seed}Control {i}"
        Path(module + ".lean").write_text(
            "import WitnessCrossDiagonalScope\n\n"
            "namespace OMA.WitnessCrossDiagonal\n\n"
            "open OMA.WitnessVaryingTrades\n\n"
            "set_option maxHeartbeats 0 in\n"
            "set_option maxRecDepth 100000 in\n"
            f"theorem {theorem} : metrics ({target}) = ({counts}) ∧\n"
            f"    ({target}).all crossOK = true := by\n"
            "  decide +kernel\n\n"
            "end OMA.WitnessCrossDiagonal\n\n"
            f"#print axioms OMA.WitnessCrossDiagonal.{theorem}\n"
        )
        print(module)


if __name__ == "__main__":
    emit()
