#!/usr/bin/env python3
"""Emit one bounded Lean certificate for each R29 crossed placement."""

import json
from pathlib import Path


def emit():
    rows = (json.loads(row) for row in Path("WitnessCrossAttachments.search.jsonl")
            .read_text().splitlines() if row.startswith("{"))
    for row in rows:
        seed, i = row["seed"], row["block"]
        assert row["screen"] == row["matches"] == row["opens"] == row["cubes"] == 0
        assert not row["controls"]
        module = f"WitnessCrossAttachments{seed.capitalize()}{i}"
        theorem = f"{seed}{i}_checked"
        counts = ",".join(str(row[name]) for name in
                          ("left_attachments","right_attachments","left","right",
                           "left_eligible","right_eligible"))
        Path(module + ".lean").write_text(
            "import WitnessCrossAttachmentsScope\n\n"
            "namespace OMA.WitnessCrossAttachments\n\n"
            "open OMA.WitnessVaryingTrades\n\n"
            "set_option maxHeartbeats 0 in\n"
            "set_option maxRecDepth 100000 in\n"
            f"theorem {theorem} : Certificate {seed}Control {i} [{counts}] := by\n"
            "  decide +kernel\n\n"
            "end OMA.WitnessCrossAttachments\n\n"
            f"#print axioms OMA.WitnessCrossAttachments.{theorem}\n"
        )
        print(module)


if __name__ == "__main__":
    emit()
