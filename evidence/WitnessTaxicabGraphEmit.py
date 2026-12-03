#!/usr/bin/env python3
"""Reconstruct local provenance for the saved R31 graph and emit its Lean checks."""

import json
from fractions import Fraction
from math import gcd
from pathlib import Path

from WitnessTaxicabGraph import HEIGHT, edges


PREFIX = "WitnessTaxicabGraph"
NAMESPACE = "OMA." + PREFIX


def ratio_key(q):
    a, b = q.numerator, q.denominator
    assert a > 0
    return b * b + a if a < b else a * a + a + b


def lean_list(values):
    return "[" + ",".join(map(str, values)) + "]"


def module(suffix, imports, declarations, audited):
    path = Path(PREFIX + suffix + ".lean")
    path.write_text(
        "".join("import " + PREFIX + dep + "\n" for dep in imports)
        + f"\nnamespace {NAMESPACE}\n\n"
        + declarations.strip() + "\n\n"
        + f"end {NAMESPACE}\n\n"
        + "".join(f"#print axioms {NAMESPACE}.{name}\n" for name in audited)
    )
    print(PREFIX + suffix)


def decide_kernel(name, proposition):
    return (
        "set_option maxHeartbeats 0 in\n"
        "set_option maxRecDepth 100000 in\n"
        f"theorem {name} : {proposition} := by\n"
        "  decide +kernel\n\n"
    )


def emit():
    data = json.loads(Path(PREFIX + ".data.json").read_text())
    origin = {}
    scopes = {}
    for m, n, p, num_parameters, num_rectangles, num_arcs in data["scopes"]:
        counts = [0, 0, 0]
        for q in range(-HEIGHT, HEIGHT + 1):
            if gcd(p, abs(q)) != 1:
                continue
            num, arcs = edges(m, n, p, q)
            for i, arc in enumerate(arcs):
                origin.setdefault(arc, (m, n, p, q, i))
            counts[0] += 1
            counts[1] += num
            counts[2] += len(arcs)
        assert counts == [num_parameters, num_rectangles, num_arcs]
        scopes[m, n, p] = counts

    buckets = [[] for _ in range(32)]
    saved = {(Fraction(u), Fraction(v), Fraction(w))
             for u, row in data["graph"] for v, w in row}
    assert saved == origin.keys()
    for u, v, w in sorted(saved):
        x, y = ratio_key(u), ratio_key(v)
        m, n, p, q, i = origin[u, v, w]
        buckets[x % 32].append(f"⟨{x},{y},⟨{m},{n},{p},{q}⟩,{i}⟩")

    parts = []
    for start in range(0, len(buckets), 4):
        suffix = f"Table{start // 4}"
        name = f"part{start // 4}"
        parts.append((suffix, name))
        literal = ",\n".join(
            "  [" + ",\n   ".join(bucket) + "]" for bucket in buckets[start:start + 4]
        )
        declaration = f"def {name} : List (List Entry) := [\n{literal}]\n\n"
        declaration += decide_kernel(f"{name}_origins", f"{name}.flatten.all Entry.checked=true")
        module(suffix, [""], declaration, [f"{name}_origins"])

    names = [name for _, name in parts]
    declaration = "def table : List (List Entry) := " + " ++ ".join(names) + "\n\n"
    declaration += decide_kernel("table_shape", "shape table=true")
    declaration += decide_kernel("table_size", "table.length=32 ∧ table.flatten.length=1776")
    declaration += (
        "theorem table_origins : table.flatten.all Entry.checked=true := by\n"
        "  simp only [table,List.flatten_append,List.all_append,"
        + ",".join(name + "_origins" for name in names) + ",Bool.and_self]\n"
    )
    module("Table", [suffix for suffix, _ in parts], declaration,
           ["table_shape", "table_size", "table_origins"])

    for m, n in sorted({(m, n) for m, n, _ in scopes}):
        for k, start in enumerate(range(1, HEIGHT + 1, 4)):
            ps = range(start, start + 4)
            counts = [sum(scopes[m, n, p][i] for p in ps) for i in range(3)]
            name = f"check{m}{n}{k}"
            args = f"{m} {n} {lean_list(ps)} " + " ".join(map(str, counts))
            declaration = decide_kernel(name, "blockCheck table " + args) + "\n"
            module(f"Block{m}{n}{k}", ["Table"], declaration, [name])


if __name__ == "__main__":
    emit()
