#!/usr/bin/env python3
"""Emit a Lean certificate module for each checked pair of sections."""

import json
from pathlib import Path


def emit():
    rows = (json.loads(row) for row in Path("WitnessCrossSections.search.jsonl")
            .read_text().splitlines() if row.startswith("{"))
    for row in rows:
        seed, i = row["seed"], row["block"]
        assert row["left"] == row["right"] == 20
        assert row["left_positive"] == row["right_positive"]
        assert row["matches"] == 2 and row["opens"] == row["known"] == 1
        assert row["cubes"] == 0 and not row["controls"]
        module = f"WitnessCrossSections{seed.capitalize()}{i}"
        theorem = f"{seed}{i}_checked"
        Path(module + ".lean").write_text(
            "import WitnessCrossSectionsScope\n\n"
            "namespace OMA.WitnessCrossSections\n\n"
            "open OMA.WitnessVaryingTrades\n\n"
            "set_option maxHeartbeats 0 in\n"
            "set_option maxRecDepth 100000 in\n"
            f"theorem {theorem} : Certificate (setup {seed}Control {i}) {row['left_positive']} := by\n"
            "  decide +kernel\n\n"
            "end OMA.WitnessCrossSections\n\n"
            f"#print axioms OMA.WitnessCrossSections.{theorem}\n"
        )
        print(module)


if __name__ == "__main__":
    emit()
