#!/usr/bin/env python3
"""Three row bases in one cube class: a streaming collision search over primitive integer rows.

PrimitiveRowFibers.official_iff_three_denominators: the official square exists iff for one primitive
shape (m, n) (coprime, 0 < m < n) there are three distinct admissible bases T (AtBase [0, m, n] T)
whose reduced denominators lie in one rational cube class.

Every primitive integer row x < y < z (gcd 1) gives such a base: with H = y^3 - x^3, K = z^3 - x^3,
g = gcd(H, K), the shape is (m, n) = (H/g, K/g) and T = x^3/g; distinct primitive rows give distinct T,
and every admissible base comes from a primitive row.  So three rows of a nine-cube grid, each divided
by its own gcd, are three primitive rows with one shape whose denominators den(T) lie in one cube class
(den(T1)/den(T2) is a cube iff den(T1) den(T2)^2 is an integer cube).

Streaming design (bounded memory, no per-row gcd, each row computed twice):
  * the shape of a row is determined by the ratio r = H/K in (0, 1); for z^3 < 2^53 the float64 quotient
    of the exact integers H, K is the correctly rounded value of r, so rows of one shape have the same
    float key (distinct shapes with equal floats are separated by the exact check);
  * primitivity uses gcd(x, y) once per (x, y) and a mask of z coprime to each divisor of x;
  * pass 1 streams the keys, x by x, into value-range bucket files of about --bucket-rows keys each
    (boundaries are sample quantiles, 8 bytes per row on disk under --tmp);
  * pass 2 sorts one bucket at a time in memory and keeps the keys that occur twice;
  * pass 3 streams the rows again, keeps those whose key is a duplicate, checks the shape exactly by
    gcd and compares the cube classes inside each shape.  The bucket files are deleted.

Output: one record per shape with two or more primitive rows (rows, denominators, same-class parts),
then a summary.  ALERT on three rows in one class.  --control FILE compares the shapes and same-class
pairs with an earlier output (the N = 1200 run of the round-9 hash design is the control).

This is a finite computational search; it is not kernel-checked.

Run:  /tmp/wss-venv/bin/python -B witness_search_row_classes.py --n-max 1200 --tmp TMPDIR --control witness_search_row_classes.n1200.jsonl
      /tmp/wss-venv/bin/python -B witness_search_row_classes.py --n-max 3000 --tmp TMPDIR --out witness_search_row_classes.n3000.jsonl
"""

import argparse
import json
import math
import sys
import time

import numpy as np


def icbrt(n):
    if n < 2:
        return n
    x = int(round(n ** (1 / 3)))
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x


def is_cube(n):
    return icbrt(n) ** 3 == n


def shape_and_den(x, y, z):
    H, K = y ** 3 - x ** 3, z ** 3 - x ** 3
    g = math.gcd(H, K)
    return (H // g, K // g), g // math.gcd(g, x ** 3)


def row_blocks(N):
    """For each x: the float keys R[y, z] = (y^3 - x^3)/(z^3 - x^3) and the mask of primitive rows x < y < z <= N."""
    cubes = np.arange(N + 1, dtype=np.int64) ** 3
    for x in range(1, N - 1):
        x3 = int(cubes[x])
        ys = np.arange(x + 1, N, dtype=np.int64)
        zs = np.arange(x + 2, N + 1, dtype=np.int64)
        H = (cubes[ys] - x3).astype(np.float64)
        K = (cubes[zs] - x3).astype(np.float64)
        ok = ys[:, None] < zs[None, :]
        gxy = np.gcd(ys, x)
        for d in np.unique(gxy[gxy > 1]).tolist():
            cop = np.gcd(zs, d) == 1
            ok[gxy == d] &= cop[None, :]
        R = H[:, None] / K[None, :]
        yield x, R, ok, ys, zs


def sample_bounds(N, shards, samples=2_000_000, seed=1):
    rng = np.random.default_rng(seed)
    t = np.sort(rng.integers(1, N + 1, size=(samples, 3)), axis=1)
    t = t[(t[:, 0] < t[:, 1]) & (t[:, 1] < t[:, 2])].astype(np.float64)
    r = (t[:, 1] ** 3 - t[:, 0] ** 3) / (t[:, 2] ** 3 - t[:, 0] ** 3)
    qs = np.quantile(r, np.linspace(0, 1, shards + 1))
    qs[0], qs[-1] = 0.0, 1.0
    return qs


def collisions(N, buckets, tmp):
    """Pass 1 streams the float keys of all primitive rows into value-range bucket files under tmp;
    pass 2 sorts each bucket (bounded memory) and keeps the keys that occur twice; pass 3 streams the
    rows again and returns the exact shape groups of the rows whose key is a duplicate."""
    import os
    bounds = sample_bounds(N, buckets)
    inner = bounds[1:-1]
    os.makedirs(tmp, exist_ok=True)
    files = [open(os.path.join(tmp, "b%04d.f64" % b), "wb") for b in range(buckets)]
    total = 0
    for _, R, ok, _, _ in row_blocks(N):
        k = R[ok]
        total += len(k)
        idx = np.searchsorted(inner, k, side="right").astype(np.uint16)
        order = np.argsort(idx, kind="stable")
        counts = np.bincount(idx, minlength=buckets)
        k = k[order]
        start = 0
        for b in np.nonzero(counts)[0].tolist():
            k[start:start + counts[b]].tofile(files[b])
            start += counts[b]
    for fh in files:
        fh.close()
    dups = []
    for b in range(buckets):
        path = os.path.join(tmp, "b%04d.f64" % b)
        k = np.sort(np.fromfile(path, dtype=np.float64))
        os.remove(path)
        if len(k) > 1:
            dups.append(np.unique(k[1:][k[1:] == k[:-1]]))
    os.rmdir(tmp)
    dup = np.unique(np.concatenate(dups)) if dups else np.zeros(0)
    groups = {}
    if len(dup):
        for x, R, ok, ys, zs in row_blocks(N):
            pos = np.minimum(np.searchsorted(dup, R), len(dup) - 1)
            sel = ok & (dup[pos] == R)
            for iy, iz in zip(*np.nonzero(sel)):
                row = (x, int(ys[iy]), int(zs[iz]))
                shape, den = shape_and_den(*row)
                groups.setdefault(shape, []).append((row, den))
    return total, len(dup), {s: v for s, v in groups.items() if len(v) >= 2}


def classes(members):
    parts = []
    for row, den in members:
        for part in parts:
            if is_cube(den * part[0][1] ** 2):
                part.append((row, den))
                break
        else:
            parts.append([(row, den)])
    return parts


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-max", type=int, default=1200)
    ap.add_argument("--bucket-rows", type=int, default=25_000_000, help="target rows per bucket file (memory bound)")
    ap.add_argument("--tmp", required=True, help="scratch directory for the bucket files (removed afterwards)")
    ap.add_argument("--out", default="-")
    ap.add_argument("--control", help="earlier output to compare shapes and same-class pairs with")
    args = ap.parse_args()
    N = args.n_max
    assert N ** 3 < 2 ** 53 and N < (1 << 21)
    t0 = time.time()
    buckets = max(1, -(-(N ** 3 // 6) // args.bucket_rows))
    total, ndup, found = collisions(N, buckets, args.tmp)
    print(json.dumps({"rows": total, "buckets": buckets, "duplicate_keys": ndup,
                      "seconds": round(time.time() - t0, 1)}), file=sys.stderr, flush=True)
    out = sys.stdout if args.out == "-" else open(args.out, "w")
    shapes, pairs, triples = 0, 0, 0
    same_class = {}
    for shape in sorted(found):
        members = sorted(set(found[shape]))
        if len(members) < 2:
            continue
        shapes += 1
        parts = [p for p in classes(members) if len(p) >= 2]
        pairs += sum(len(p) * (len(p) - 1) // 2 for p in parts)
        rec = {"shape": list(shape), "rows": [[list(r), d] for r, d in members],
               "same_class": [[list(r) for r, _ in p] for p in parts]}
        if parts:
            same_class[shape] = sorted(tuple(sorted(tuple(r) for r, _ in p)) for p in parts)
        if any(len(p) >= 3 for p in parts):
            triples += 1
            print(json.dumps({"ALERT": "three rows in one cube class", **rec}), file=sys.stderr, flush=True)
        print(json.dumps(rec), file=out, flush=True)
    summary = {"summary": True, "n_max": N, "primitive_rows": total, "buckets": buckets, "duplicate_keys": ndup,
               "shapes_with_two_rows": shapes, "same_class_pairs": pairs, "same_class_triples": triples,
               "seconds": round(time.time() - t0, 1)}
    if args.control:
        ref_shapes, ref_same = set(), {}
        with open(args.control) as fh:
            for line in fh:
                r = json.loads(line)
                if "shape" in r:
                    ref_shapes.add(tuple(r["shape"]))
                    if r["same_class"]:
                        ref_same[tuple(r["shape"])] = sorted(tuple(sorted(tuple(x) for x in p))
                                                             for p in r["same_class"])
        mine = {tuple(s) for s in found if len(set(found[s])) >= 2}
        summary["control"] = {"file": args.control, "same_shapes": mine == ref_shapes,
                              "same_class_pairs_equal": same_class == ref_same,
                              "missing": len(ref_shapes - mine), "extra": len(mine - ref_shapes)}
    print(json.dumps(summary), file=out, flush=True)


if __name__ == "__main__":
    main()
