#!/usr/bin/env python3
"""Emit separate Lean roster-pair checks from the stored R26 checkpoint."""

import json
from pathlib import Path


def emit():
    rows = (json.loads(row) for row in Path("WitnessPairClosure.search.jsonl")
            .read_text().splitlines() if row.startswith("{"))
    for data in rows:
        seed = data["seed"]
        results = data["results"]
        assert len(results) % 2 == 0
        assert all(not row["new_lines"] for row in results)
        for i in range(len(results) // 2):
            part = results[2*i:2*i+2]
            tested = sum(row["tested"] for row in part)
            positive = sum(row["positive"] for row in part)
            theorem = f"{seed}{i}_counts"
            module = f"WitnessPairClosure{seed.capitalize()}{i}"
            Path(module + ".lean").write_text(
                "import WitnessPairClosure\n\n"
                "namespace OMA.WitnessPairClosure\n\n"
                "open OMA.WitnessVaryingTrades\n\n"
                "set_option maxHeartbeats 0 in\n"
                "set_option maxRecDepth 100000 in\n"
                f"theorem {theorem} : totals (block {seed} {i}) = ({tested},{positive},0) := by\n"
                "  decide +kernel\n\n"
                "end OMA.WitnessPairClosure\n\n"
                f"#print axioms OMA.WitnessPairClosure.{theorem}\n"
            )
            print(module)


if __name__ == "__main__":
    emit()
