#!/usr/bin/env python3
"""Aggregate witness_search_parametric_curves.py output (JSONL on stdin, one record per curve)."""

import collections
import json
import sys


def main():
    by_degree = collections.defaultdict(lambda: collections.Counter())
    min_pos = {}
    branch = collections.defaultdict(collections.Counter)
    hit_pairs = collections.defaultdict(set)
    hit_kinds = collections.Counter()
    witnesses = []
    examples = {}
    for line in sys.stdin:
        try:
            r = json.loads(line)
        except json.JSONDecodeError:
            continue
        if "degree" not in r:
            continue
        d = r["degree"]
        c = by_degree[d]
        c["curves"] += 1
        c["curves_with_positive_rectangle"] += r["rect_positive"]
        for key in ("pairs", "degenerate", "positive", "t_tested", "cube_hits"):
            c[key] += r[key]
        for B, n in r["branch_hist"]:
            branch[d][B] += n
        for best in r["best_positive"]:
            if d not in min_pos or best["B"] < min_pos[d][0]:
                min_pos[d] = (best["B"], r["curve"], best["row"], best["col"], best["degN"])
        for h in r["hits"]:
            hit_pairs[d].add((json.dumps(r["curve"]), tuple(h["row"]), tuple(h["col"])))
            kind = ("distinct" if h["distinct"] else "repeated") + "/" + \
                   ("positive" if h["positive"] else "signed")
            hit_kinds[kind] += 1
            examples.setdefault(kind, {**h, "degree": d})
            if h["distinct"] and h["positive"]:
                witnesses.append(h)
    for d in sorted(by_degree):
        c = by_degree[d]
        low = sorted(branch[d].items())[:6]
        print(json.dumps({"degree": d, **c, "pairs_with_cube_hit": len(hit_pairs[d]),
                          "lowest_branch_counts": low,
                          "min_branch_positive": min_pos.get(d)}))
    print(json.dumps({"cube_hits_by_kind": hit_kinds, "witnesses": witnesses,
                      "example_hits": examples}))


if __name__ == "__main__":
    main()
