#!/usr/bin/env python3
"""Emit one bounded Lean certificate for each R30 placement."""

import json
from pathlib import Path


def emit():
    rows = (json.loads(row) for row in Path("WitnessCrossDifference.search.jsonl")
            .read_text().splitlines() if row.startswith("{"))
    for row in rows:
        seed, i = row["seed"], row["block"]
        assert row["cubes_x"] == 2 and row["opens"] == row["known"] == 1
        assert row["cubes_t"] == 0 and not row["controls"]
        module = f"WitnessCrossDifference{seed.capitalize()}{i}"
        theorem = f"{seed}{i}_checked"
        counts = ",".join(str(row[name]) for name in ("first","points","positive","positive_x3"))
        Path(module + ".lean").write_text(
            "import WitnessCrossDifferenceScope\n\n"
            "namespace OMA.WitnessCrossDifference\n\n"
            "open OMA.WitnessVaryingTrades\n"
            "open OMA.WitnessCrossSections (setup)\n\n"
            "set_option maxHeartbeats 0 in\n"
            "set_option maxRecDepth 100000 in\n"
            f"theorem {theorem} : Certificate (setup {seed}Control {i}) [{counts}] := by\n"
            "  decide +kernel\n\n"
            "end OMA.WitnessCrossDifference\n\n"
            f"#print axioms OMA.WitnessCrossDifference.{theorem}\n"
        )
        print(module)


if __name__ == "__main__":
    emit()
