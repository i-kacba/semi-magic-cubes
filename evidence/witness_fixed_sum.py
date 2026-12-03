#!/usr/bin/env python3
"""Fixed common sums in the original square: integral crossing completions and per-S enumeration.

Write the square in cube values (positive integers)

    [C U V]
    [W F G]
    [Z H K]

All six line sums are equal (to S) exactly when

    U + V = W + Z,   G - H = U - W,   F - K = V - W,   C = F + G - Z,   S = C + U + V

(WitnessFixedSum.lean, `square_iff`).  So the corner's row partners and column partners form a
taxicab equality u^3 + v^3 = w^3 + z^3 (the *crossing*), and for a fixed crossing every integral
square is given by a positive solution (g, h) of g^3 - h^3 = u^3 - w^3 and a positive solution (f, k)
of f^3 - k^3 = v^3 - w^3, with C = f^3 + g^3 - z^3.  Each difference d != 0 of two positive cubes has
finitely many representations: a = g - h is a divisor of |d| with a^3 < |d| and 12|d|/a - 3a^2 =
(6h + 3a)^2 (WitnessFixedSum.lean, `diff_cube_divisor`), so factoring the two differences lists all
integral completions of the crossing, with C and the five other cells unbounded.  The eight
symmetries fixing the corner (transpose, swap rows 2-3, swap columns 2-3) act transitively on the
eight placements of one taxicab equality, so one placement per equality covers every square that has
the equality as the crossing at some cell.

Modes:
  --crossings B          every taxicab equality with all four roots <= B, in sum bands of about
                         --band-pairs pairs (sorted numpy sums), completed and classified; one JSON
                         record per band, resumable (bands already in --out are skipped);
  --taxicab N ...        all crossings of given (high-multiplicity) sums of two cubes, found by
                         factoring N = (y + z)(y^2 - yz + z^2);
  --per-s S ...          all positive triples x < y < z with x^3 + y^3 + z^3 = S (factoring S - x^3
                         for every x), then every 3 x 3 pattern of three disjoint rows and three
                         disjoint columns among them; resumable by x-range with --x-chunk;
  --controls             the checks listed in witness_search.md section 17;
  --band-complete F      round 13: complete the crossings listed by witness_fixed_sum_band (C) in the band
                         file F (all roots <= --nhi, largest root > --nlo), skipping exactly the crossings
                         completed in rounds 11 and 12 (prior_coverage); one record per band, resumable;
  --summarize-band OUT   totals of a --band-complete output, its primitive eight-cube forms not in
                         witness_fixed_sum.eight_cube.jsonl, and the corners with the largest first non-cube
                         prime (the C2 statistic).

Classification of a completion: degenerate (two equal cells among the eight), corner <= 0,
eight-cube (eight distinct positive cubes, positive non-cube corner: saved with the first prime
p = 1 (mod 3) at which the corner is a non-cube), and a witness (nine distinct positive cubes: ALERT).

This is a finite computation, not a proof; WitnessFixedSum.lean proves the identities, the divisor
criterion and checked instances.

Run:  /tmp/wss-venv/bin/python -B witness_fixed_sum.py --controls
      nice -n 19 /tmp/wss-venv/bin/python -B witness_fixed_sum.py --crossings 100000 --out witness_fixed_sum.crossings_100000.jsonl --max-bands 10
"""

import argparse
import json
import math
import os
import sys
import time

import numpy as np
import cypari2

pari = cypari2.Pari()
pari.allocatemem(1 << 30)
STOP_FILES = ["STOP", "../STOP"]


def stopped():
    return any(os.path.exists(f) for f in STOP_FILES)


def icbrt(n):
    """Floor of the real cube root of an integer n >= 0."""
    if n < 2:
        return max(n, 0)
    x = int(round(n ** (1.0 / 3)))
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x


def is_cube(n):
    return n > 0 and icbrt(n) ** 3 == n


def factor_dict(n):
    fa = pari.factor(n)
    return {int(fa[i, 0]): int(fa[i, 1]) for i in range(int(pari.matsize(fa)[0]))}


def divisors_upto(n, bound, fac=None):
    """All divisors a of n > 0 with a <= bound (from the PARI factorization, or a given one)."""
    fac = fac if fac is not None else factor_dict(n)
    out = [1]
    for p, e in fac.items():
        new = []
        for d in out:
            x = d
            for _ in range(e + 1):
                if x > bound:
                    break
                new.append(x)
                x *= p
        out = new
    return out


def factor_diff(x, y):
    """Factorization of x^3 - y^3 (x > y >= 1) from the two factors (x - y)(x^2 + xy + y^2)."""
    fac = factor_dict(x - y)
    for p, e in factor_dict(x * x + x * y + y * y).items():
        fac[p] = fac.get(p, 0) + e
    return fac


_REPS = []


def _reps_lib():
    """witness_fixed_sum_reps.so (the same criterion in C, for |d| < 2^62), or None if it is not built."""
    if not _REPS:
        import ctypes
        try:
            lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "witness_fixed_sum_reps.so"))
            lib.reps.restype = ctypes.c_int
            lib.reps.argtypes = [ctypes.c_uint64, ctypes.c_int, ctypes.POINTER(ctypes.c_uint64),
                                 ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_uint64), ctypes.c_int]
            _REPS.append((lib, ctypes))
        except OSError:
            _REPS.append(None)
    return _REPS[0]


def diff_reps(d, fac=None):
    """All (g, h) with g, h >= 1 and g^3 - h^3 = d (d != 0); fac: the factorization of |d| if known."""
    n = abs(d)
    lib = _reps_lib() if n < 1 << 62 else None
    if lib:
        lib, ct = lib
        fac = fac if fac is not None else factor_dict(n)
        k = len(fac)
        P, E, buf = (ct.c_uint64 * (k + 1))(*fac.keys()), (ct.c_int * (k + 1))(*fac.values()), (ct.c_uint64 * 256)()
        c = lib.reps(n, k, P, E, buf, 128)
        assert 0 <= c <= 128, (d, c)
        pairs = [(buf[2 * i], buf[2 * i + 1]) for i in range(c)]
        return sorted(pairs if d > 0 else [(h, g) for g, h in pairs])
    out = []
    for a in divisors_upto(n, icbrt(n), fac):
        if a ** 3 >= n:
            continue
        t = 12 * (n // a) - 3 * a * a
        if t <= 0:
            continue
        s = math.isqrt(t)
        if s * s != t or (s - 3 * a) % 6:
            continue
        h = (s - 3 * a) // 6
        if h < 1:
            continue
        out.append((h + a, h) if d > 0 else (h, h + a))
    return sorted(out)


def sum_reps(N, fac=None):
    """All (y, z) with 1 <= y <= z and y^3 + z^3 = N, from divisors m = y + z of N in [N^(1/3), (4N)^(1/3)]."""
    out = []
    lo, hi = icbrt(N), icbrt(4 * N) + 1
    for m in divisors_upto(N, hi, fac):
        if m < lo:
            continue
        p = N // m
        r = m * m - p
        if r < 0 or r % 3:
            continue
        P = r // 3
        disc = m * m - 4 * P
        if disc < 0:
            continue
        s = math.isqrt(disc)
        if s * s != disc or (m - s) % 2:
            continue
        y, z = (m - s) // 2, (m + s) // 2
        if y >= 1 and y ** 3 + z ** 3 == N:
            out.append((y, z))
    return sorted(set(out))


def first_noncube_prime(v):
    for p in range(7, 10 ** 6, 6):
        if all(p % q for q in range(2, int(p ** 0.5) + 1)) and v % p and pow(v % p, (p - 1) // 3, p) != 1:
            return p
    return None


def complete(u, v, w, z):
    """Integral completions of the crossing U = u^3, V = v^3 (row) and W = w^3, Z = z^3 (column)."""
    U, V, W, Z = u ** 3, v ** 3, w ** 3, z ** 3
    assert U + V == W + Z and len({u, v, w, z}) == 4
    GH = diff_reps(U - W, factor_diff(max(u, w), min(u, w)))
    FK = diff_reps(V - W, factor_diff(max(v, w), min(v, w)))
    counts = {"degenerate": 0, "corner_nonpositive": 0, "eight_cube": 0, "witness": 0}
    found = []
    for g, h in GH:
        for f, k in FK:
            roots = [u, v, w, z, f, g, h, k]
            C = f ** 3 + g ** 3 - Z
            if len(set(roots)) < 8:
                counts["degenerate"] += 1
                continue
            if C <= 0:
                counts["corner_nonpositive"] += 1
                continue
            square = [[None, u, v], [w, f, g], [z, h, k]]
            if is_cube(C):
                c = icbrt(C)
                if c in roots:
                    counts["degenerate"] += 1
                    continue
                counts["witness"] += 1
                square[0][0] = c
                found.append({"kind": "WITNESS", "square_roots": square, "S": str(C + U + V)})
                continue
            counts["eight_cube"] += 1
            found.append({"kind": "eight_cube", "square_roots": square, "corner": str(C), "S": str(C + U + V),
                          "noncube_prime": first_noncube_prime(C)})
    return len(GH), len(FK), counts, found


def pairs_below(X, B):
    """Number of 1 <= u <= v <= B with u^3 + v^3 < X."""
    u = np.arange(1, B + 1, dtype=np.int64)
    rem = X - 1 - u ** 3
    ok = rem >= u ** 3
    vmax = np.minimum(B, np.floor(np.cbrt(np.maximum(rem, 0).astype(float)) + 1e-9).astype(np.int64))
    # exact correction of the float cube root
    vmax = np.where((vmax + 1) ** 3 <= rem, vmax + 1, vmax)
    vmax = np.where(vmax ** 3 > rem, vmax - 1, vmax)
    return int(np.where(ok, vmax - u + 1, 0).clip(min=0).sum())


def band_bounds(B, band_pairs):
    total = B * (B + 1) // 2
    nb = max(1, -(-total // band_pairs))
    top = 2 * B ** 3 + 1
    bounds = [2]
    for i in range(1, nb):
        target = i * total // nb
        lo, hi = bounds[-1], top
        while lo < hi:
            mid = (lo + hi) // 2
            if pairs_below(mid, B) < target:
                lo = mid + 1
            else:
                hi = mid
        bounds.append(lo)
    bounds.append(top)
    return bounds


def band_equalities(L, R, B):
    """Sums in [L, R) with at least two representations u^3 + v^3, 1 <= u <= v <= B, and their representations."""
    parts = []
    umax = min(B, icbrt((R - 1) // 2))
    for u in range(1, umax + 1):
        u3 = u ** 3
        lo = u if L - u3 <= u3 else max(u, icbrt(L - u3 - 1) + 1)
        hi = min(B, icbrt(R - 1 - u3))
        if lo <= hi:
            v = np.arange(lo, hi + 1, dtype=np.int64)
            parts.append(u3 + v ** 3)
    if not parts:
        return 0, {}
    s = np.concatenate(parts)
    n = len(s)
    del parts
    s.sort()
    dup = np.unique(s[1:][s[1:] == s[:-1]])
    del s
    reps = {}
    for N in dup.tolist():
        uu = np.arange(1, icbrt(N // 2) + 1, dtype=np.int64)
        r = N - uu ** 3
        vv = np.round(np.cbrt(r.astype(float))).astype(np.int64)
        ok = (vv ** 3 == r) & (vv >= uu) & (vv <= B)
        reps[N] = list(zip(uu[ok].tolist(), vv[ok].tolist()))
    return n, reps


def process_equalities(reps_by_sum, B, tag):
    rec = {"equalities": 0, "primitive": 0, "max_reps": 0, "completions": {"degenerate": 0, "corner_nonpositive": 0,
                                                                          "eight_cube": 0, "witness": 0},
           "max_diff_reps": 0, "max_root_seen": 0, "found": []}
    for N, reps in reps_by_sum.items():
        rec["max_reps"] = max(rec["max_reps"], len(reps))
        for i in range(len(reps)):
            for j in range(i + 1, len(reps)):
                (u, v), (w, z) = reps[i], reps[j]
                rec["equalities"] += 1
                if math.gcd(math.gcd(u, v), math.gcd(w, z)) == 1:
                    rec["primitive"] += 1
                ngh, nfk, counts, found = complete(u, v, w, z)
                rec["max_diff_reps"] = max(rec["max_diff_reps"], ngh, nfk)
                for key in counts:
                    rec["completions"][key] += counts[key]
                for f in found:
                    f["crossing"] = [u, v, w, z]
                    f["T"] = str(N)
                    rec["max_root_seen"] = max(rec["max_root_seen"], max(x for row in f["square_roots"]
                                                                         for x in row if x is not None))
                    if f["kind"] == "WITNESS":
                        print(json.dumps({"ALERT": "nine distinct positive cubes", "tag": tag, **f}),
                              file=sys.stderr, flush=True)
                rec["found"].extend(found)
    return rec


def run_crossings(B, band_pairs, out_path, max_bands):
    bounds = band_bounds(B, band_pairs)
    done = set()
    if os.path.exists(out_path):
        with open(out_path) as fh:
            for line in fh:
                if line.startswith("{"):
                    done.add(json.loads(line)["band"])
    todo = [i for i in range(len(bounds) - 1) if i not in done]
    print(json.dumps({"B": B, "bands": len(bounds) - 1, "done": len(done), "todo": len(todo)}), flush=True)
    for i in todo[:max_bands] if max_bands else todo:
        if stopped():
            print(json.dumps({"stopped": "STOP file present"}), flush=True)
            return
        t0 = time.time()
        n, reps = band_equalities(bounds[i], bounds[i + 1], B)
        rec = process_equalities(reps, B, f"B={B} band={i}")
        rec.update(band=i, L=bounds[i], R=bounds[i + 1], pairs=n, sums_with_2_reps=len(reps),
                   seconds=round(time.time() - t0, 1))
        with open(out_path, "a") as fh:
            fh.write(json.dumps(rec) + "\n")
        print(json.dumps({k: rec[k] for k in ("band", "pairs", "equalities", "completions", "seconds")}), flush=True)


def per_s(S, x_chunk=0, x_start=1):
    """Positive triples x < y < z with x^3 + y^3 + z^3 = S, for x in [x_start, x_start + x_chunk) (all if 0)."""
    xmax = icbrt(S // 3)
    x_end = xmax if not x_chunk else min(xmax, x_start + x_chunk - 1)
    out = []
    for x in range(x_start, x_end + 1):
        for y, z in sum_reps(S - x ** 3):
            if x < y < z:
                out.append((x, y, z))
    return out, x_end, xmax


def squares_from_triples(S, triples):
    """All 3 x 3 arrangements (up to the symmetries fixing the corner) of nine distinct roots whose rows
    and columns are among the triples; the completion is the crossing identity inside the triple set."""
    lines = {frozenset(t) for t in triples}
    through = {}
    for t in triples:
        for x in t:
            through.setdefault(x, []).append(t)
    found = []
    for c, ts in through.items():
        for i in range(len(ts)):
            for j in range(len(ts)):
                if i == j:
                    continue
                r, q = ts[i], ts[j]
                if set(r) & set(q) != {c}:
                    continue
                u, v = [x for x in r if x != c]
                w, z = [x for x in q if x != c]
                for (u1, v1) in ((u, v), (v, u)):
                    for (w1, z1) in ((w, z), (z, w)):
                        U, V, W = u1 ** 3, v1 ** 3, w1 ** 3
                        for t2 in through.get(w1, []):
                            if t2 == q or c in t2:
                                continue
                            f0, g0 = [x for x in t2 if x != w1]
                            for f, g in ((f0, g0), (g0, f0)):
                                H, Kv = g ** 3 - (U - W), f ** 3 - (V - W)
                                if not (is_cube(H) and is_cube(Kv)):
                                    continue
                                h, k = icbrt(H), icbrt(Kv)
                                cells = [c, u1, v1, w1, f, g, z1, h, k]
                                if len(set(cells)) == 9 and frozenset((z1, h, k)) in lines \
                                        and frozenset((u1, f, h)) in lines and frozenset((v1, g, k)) in lines:
                                    found.append([[c, u1, v1], [w1, f, g], [z1, h, k]])
    return found


TA = [87539319, 6963472309248, 48988659276962496, 24153319581254312065344]  # Ta(3) .. Ta(6)


def high_multiplicity_sums(B, min_reps=3):
    """Sums of two cubes with at least min_reps representations, all roots <= B (complete for this B)."""
    out = {}
    bounds = band_bounds(B, 40_000_000)
    for i in range(len(bounds) - 1):
        _, reps = band_equalities(bounds[i], bounds[i + 1], B)
        out.update({N: r for N, r in reps.items() if len(r) >= min_reps})
    return out


def run_fresh(B_seed, lam_max, out_path, lam_from=1):
    """Crossings of N = lam^3 T for T with >= 3 representations (roots <= B_seed) and Ta(3..6), for
    lam_from <= lam <= lam_max, whenever N has a representation not divisible by lam (lam = 1: all)."""
    seeds = high_multiplicity_sums(B_seed)
    for T in TA:
        seeds.setdefault(T, sum_reps(T))
    done = set()
    if os.path.exists(out_path):
        with open(out_path) as fh:
            done = {json.loads(line)["lam"] for line in fh if line.startswith("{")}
    for lam in range(lam_from, lam_max + 1):
        if lam in done:
            continue
        if stopped():
            return
        t0 = time.time()
        rec = {"lam": lam, "seeds": len(seeds), "numbers": 0, "with_new_reps": 0, "equalities": 0,
               "completions": {"degenerate": 0, "corner_nonpositive": 0, "eight_cube": 0, "witness": 0},
               "max_reps": 0, "max_root_seen": 0, "found": []}
        for T, reps0 in sorted(seeds.items()):
            N = lam ** 3 * T
            reps = sum_reps(N) if lam > 1 else reps0
            rec["numbers"] += 1
            if lam > 1 and all(y % lam == 0 and z % lam == 0 for y, z in reps):
                continue
            rec["with_new_reps"] += 1
            r = process_equalities({N: reps}, None, f"lam={lam} T={T}")
            rec["equalities"] += r["equalities"]
            rec["max_reps"] = max(rec["max_reps"], r["max_reps"])
            rec["max_root_seen"] = max(rec["max_root_seen"], r["max_root_seen"])
            for k in r["completions"]:
                rec["completions"][k] += r["completions"][k]
            rec["found"].extend(r["found"])
        rec["seconds"] = round(time.time() - t0, 1)
        with open(out_path, "a") as fh:
            fh.write(json.dumps(rec) + "\n")
        print(json.dumps({k: rec[k] for k in ("lam", "numbers", "with_new_reps", "equalities", "completions",
                                               "max_reps", "seconds")}), flush=True)


def run_seeds(B, out_path, max_bands):
    """The sums with at least three representations, roots <= B, band by band (resumable): the seeds of
    --fresh2.  One record per band: {"band", "seeds": [[N, [[y, z], ...]], ...]}."""
    bounds = band_bounds(B, 40_000_000)
    done = set()
    if os.path.exists(out_path):
        with open(out_path) as fh:
            done = {json.loads(line)["band"] for line in fh if line.startswith("{")}
    todo = [i for i in range(len(bounds) - 1) if i not in done]
    print(json.dumps({"B": B, "bands": len(bounds) - 1, "done": len(done), "todo": len(todo)}), flush=True)
    for i in todo[:max_bands] if max_bands else todo:
        if stopped():
            return
        t0 = time.time()
        _, reps = band_equalities(bounds[i], bounds[i + 1], B)
        seeds = [[str(N), r] for N, r in sorted(reps.items()) if len(r) >= 3]
        with open(out_path, "a") as fh:
            fh.write(json.dumps({"band": i, "seeds": seeds, "seconds": round(time.time() - t0, 1)}) + "\n")
        print(json.dumps({"band": i, "seeds": len(seeds), "seconds": round(time.time() - t0, 1)}), flush=True)


ROUND11_SEED_BOUND, ROUND11_LAM = 20000, 1000


def run_fresh2(seeds_path, lam_max, block, out_path, max_blocks):
    """Crossings of N = lam^3 T, 2 <= lam <= lam_max, for every seed T of seeds_path (all sums with >= 3
    representations and roots <= 100000), in blocks of `block` seeds (resumable).  N is used only if it
    has a representation not divisible by lam (non-homothetic), and only crossings with at least one
    non-homothetic representation are completed; pairs of two homothetic representations are counted
    and skipped.  Deduplicated against round 11 (seeds with roots <= 20000 at lam <= 1000, and the box,
    i.e. lam = 1) and against repeated N across seeds.  Seeds with 4 representations come first."""
    seeds = []
    with open(seeds_path) as fh:
        for line in fh:
            if line.startswith("{"):
                seeds.extend((int(N), [tuple(x) for x in r]) for N, r in json.loads(line)["seeds"])
    seeds.sort(key=lambda s: (-len(s[1]), s[0]))

    def normal(T):
        """(T0, g): T = g^3 T0 with g the gcd of all roots of all representations of T."""
        g = 0
        for y, z in sum_reps(T):
            g = math.gcd(g, math.gcd(y, z))
        return T // g ** 3, g
    # round 11 handled mu^3 T_old for its seeds T_old (roots <= 20000, and Ta(5), Ta(6)) and mu <= 1000
    old = {}
    for T, reps_T in seeds:
        if max(max(y, z) for y, z in reps_T) <= ROUND11_SEED_BOUND:
            T0, h = normal(T)
            old.setdefault(T0, set()).add(h)
    for T in TA[2:]:
        T0, h = normal(T)
        old.setdefault(T0, set()).add(h)

    def round11_covered(T0, g, lam):
        return any((lam * g) % h == 0 and 1 <= lam * g // h <= ROUND11_LAM for h in old.get(T0, ()))
    done_blocks, seen_N = set(), set()
    if os.path.exists(out_path):
        with open(out_path) as fh:
            for line in fh:
                if line.startswith("{"):
                    r = json.loads(line)
                    done_blocks.add(r["block"])
                    seen_N.update(int(x) for x in r["processed_N"])
    nblocks = -(-len(seeds) // block)
    print(json.dumps({"seeds": len(seeds), "blocks": nblocks, "done": len(done_blocks)}), flush=True)
    ran = 0
    for b in range(nblocks):
        if b in done_blocks:
            continue
        if stopped() or (max_blocks and ran >= max_blocks):
            return
        t0 = time.time()
        rec = {"block": b, "lam_max": lam_max, "seeds": 0, "numbers": 0, "skipped_round11": 0,
               "skipped_duplicate_N": 0, "non_homothetic_N": 0, "crossings": 0, "homothetic_pairs_skipped": 0,
               "box_crossings_skipped": 0, "max_reps": 0,
               "completions": {"degenerate": 0, "corner_nonpositive": 0, "eight_cube": 0, "witness": 0},
               "max_root_seen": 0, "found": [], "processed_N": []}
        for T, reps_T in seeds[b * block:(b + 1) * block]:
            rec["seeds"] += 1
            T0, g = normal(T)
            facT = factor_dict(T)
            for lam in range(2, lam_max + 1):
                rec["numbers"] += 1
                if round11_covered(T0, g, lam):
                    rec["skipped_round11"] += 1
                    continue
                N = lam ** 3 * T
                if N in seen_N:
                    rec["skipped_duplicate_N"] += 1
                    continue
                fac = dict(facT)
                for p, e in factor_dict(lam).items():
                    fac[p] = fac.get(p, 0) + 3 * e
                reps = sum_reps(N, fac)
                new = [r for r in reps if r[0] % lam or r[1] % lam]
                if not new:
                    continue
                seen_N.add(N)
                rec["processed_N"].append(str(N))
                rec["non_homothetic_N"] += 1
                rec["max_reps"] = max(rec["max_reps"], len(reps))
                for i in range(len(reps)):
                    for j in range(i + 1, len(reps)):
                        (u, v), (w, z) = reps[i], reps[j]
                        if not ((u % lam or v % lam) or (w % lam or z % lam)):
                            rec["homothetic_pairs_skipped"] += 1
                            continue
                        if max(u, v, w, z) <= 100000:
                            rec["box_crossings_skipped"] += 1
                            continue
                        rec["crossings"] += 1
                        _, _, counts, found = complete(u, v, w, z)
                        for k in counts:
                            rec["completions"][k] += counts[k]
                        for f in found:
                            f.update(crossing=[u, v, w, z], T=str(T), lam=lam)
                            rec["max_root_seen"] = max(rec["max_root_seen"], max(
                                x for row in f["square_roots"] for x in row if x is not None))
                            if f["kind"] == "WITNESS":
                                print(json.dumps({"ALERT": "nine distinct positive cubes", **f}), file=sys.stderr,
                                      flush=True)
                        rec["found"].extend(found)
        rec["seconds"] = round(time.time() - t0, 1)
        with open(out_path, "a") as fh:
            fh.write(json.dumps(rec) + "\n")
        ran += 1
        print(json.dumps({k: rec[k] for k in ("block", "seeds", "non_homothetic_N", "crossings", "completions",
                                               "max_reps", "seconds")}), flush=True)


def prior_coverage(seeds_path, fresh2_path, smax):
    """Exact replay of the coverage rules of round 11 (run_fresh, seeds with >= 3 representations with roots
    <= 20000 and Ta(3..6), lam <= 1000) and round 12 (run_fresh2), for sums N <= smax.  Returns
    covered(N, rep1, rep2): "round11" or "round12" if that round completed the crossing rep1 = rep2 of N,
    else None."""
    seeds = []
    with open(seeds_path) as fh:
        for line in fh:
            if line.startswith("{"):
                seeds.extend((int(N), [tuple(x) for x in r]) for N, r in json.loads(line)["seeds"])
    seeds.sort(key=lambda s: (-len(s[1]), s[0]))
    # round 11 completed every crossing of lam^3 T (lam = 1 only with all representations for the Ta numbers;
    # lam >= 2 when some representation of lam^3 T is not divisible by lam)
    seeds11 = [T for T, r in seeds if sum(1 for y, z in r if max(y, z) <= ROUND11_SEED_BOUND) >= 3]
    cand11 = {}
    for T in seeds11 + TA:
        for lam in range(1 if T in TA else 2, ROUND11_LAM + 1):
            N = lam ** 3 * T
            if N > smax:
                break
            cand11.setdefault(N, []).append(lam)
    # round 12 completed, for each processed N, the crossings with a representation not divisible by the lam
    # of the first (seed, lam) in its order that processed N
    processed = set()
    with open(fresh2_path) as fh:
        for line in fh:
            if line.startswith("{"):
                processed.update(N for N in map(int, json.loads(line)["processed_N"]) if N <= smax)

    def normal(T):
        g = 0
        for y, z in sum_reps(T):
            g = math.gcd(g, math.gcd(y, z))
        return T // g ** 3, g
    old = {}
    for T, reps_T in seeds:
        if max(max(y, z) for y, z in reps_T) <= ROUND11_SEED_BOUND:
            T0, h = normal(T)
            old.setdefault(T0, set()).add(h)
    for T in TA[2:]:
        T0, h = normal(T)
        old.setdefault(T0, set()).add(h)
    norm, lam12, reps_cache = {}, {}, {}
    cand12 = {}  # N -> its (seed, lam) with N = lam^3 T, in the order of run_fresh2
    for T, _ in seeds:
        for lam in range(2, 1001):
            N = lam ** 3 * T
            if N > smax:
                break
            if N in processed:
                cand12.setdefault(N, []).append((T, lam))

    def all_reps(N):
        if N not in reps_cache:
            reps_cache[N] = sum_reps(N)
        return reps_cache[N]

    def lam_of(N):
        if N not in lam12:
            lam12[N] = None
            for T, lam in cand12[N]:
                if T not in norm:
                    norm[T] = normal(T)
                T0, g = norm[T]
                if any((lam * g) % h == 0 and 1 <= lam * g // h <= ROUND11_LAM for h in old.get(T0, ())):
                    continue
                if any(y % lam or z % lam for y, z in all_reps(N)):
                    lam12[N] = lam
                    break
            assert lam12[N] is not None, N
        return lam12[N]

    def covered(N, rep1, rep2):
        if N in cand11 and any(lam == 1 or any(y % lam or z % lam for y, z in all_reps(N)) for lam in cand11[N]):
            return "round11"
        if N in processed:
            lam = lam_of(N)
            if any(x % lam for x in rep1 + rep2):
                return "round12"
        return None
    covered.sizes = {"round11_sums": len(cand11), "round12_sums": len(processed)}
    return covered


def run_band_complete(band_path, nlo, nhi, out_path, max_seconds, seeds_path, fresh2_path):
    """Complete the crossings listed by witness_fixed_sum_band (sums whose representations have all roots
    <= nhi, one of them > nlo): every pair of representations not both with roots <= nlo, minus the crossings
    completed in rounds 11 and 12 (prior_coverage).  One record per band of the band file (resumable by L)."""
    done, offset = set(), 0
    if os.path.exists(out_path):
        with open(out_path) as fh:
            for line in fh:
                if line.startswith("{"):
                    r = json.loads(line)
                    done.add(r["L"])
                    offset = max(offset, r.get("end_offset", 0))
    covered = prior_coverage(seeds_path, fresh2_path, 2 * nhi ** 3)
    print(json.dumps({"band_file": band_path, "nlo": nlo, "nhi": nhi, "bands_done": len(done), "offset": offset,
                      "diff_reps": "C" if _reps_lib() else "python", **covered.sizes}), flush=True)
    t_start, groups = time.time(), []
    with open(band_path, "rb") as fh, open(out_path, "a") as out:
        fh.seek(offset)  # bands are completed in file order: everything before the last end_offset is done
        pos = offset
        for raw in fh:
            pos += len(raw)
            line = raw.decode("ascii")
            if not line.endswith("\n"):
                break  # a band still being written
            if not line.startswith("#band"):
                groups.append(line)
                continue
            parts = line.split()
            L, R, c_equalities = parts[1], parts[2], int(parts[5])
            if L in done:
                groups = []
                continue
            if stopped() or (max_seconds and time.time() - t_start > max_seconds):
                return
            t0 = time.time()
            rec = {"L": L, "R": R, "nlo": nlo, "nhi": nhi, "sums": 0, "equalities": 0, "skipped_round11": 0,
                   "skipped_round12": 0, "crossings": 0, "primitive": 0, "max_reps": 0, "max_diff_reps": 0,
                   "completions": {"degenerate": 0, "corner_nonpositive": 0, "eight_cube": 0, "witness": 0},
                   "found": []}
            for g in groups:
                x = list(map(int, g.split()))
                S, k = x[0], x[1]
                reps = [(x[2 + 2 * i], x[3 + 2 * i]) for i in range(k)]
                assert len(x) == 2 + 2 * k and all(a ** 3 + b ** 3 == S for a, b in reps)
                rec["sums"] += 1
                rec["max_reps"] = max(rec["max_reps"], k)
                for i in range(k):
                    for j in range(i + 1, k):
                        (u, v), (w, z) = reps[i], reps[j]
                        if max(v, z) <= nlo:
                            continue
                        rec["equalities"] += 1
                        why = covered(S, (u, v), (w, z))
                        if why:
                            rec["skipped_" + why] += 1
                            continue
                        rec["crossings"] += 1
                        rec["primitive"] += math.gcd(math.gcd(u, v), math.gcd(w, z)) == 1
                        ngh, nfk, counts, found = complete(u, v, w, z)
                        rec["max_diff_reps"] = max(rec["max_diff_reps"], ngh, nfk)
                        for key in counts:
                            rec["completions"][key] += counts[key]
                        for f in found:
                            f.update(crossing=[u, v, w, z], T=str(S))
                            if f["kind"] == "WITNESS":
                                print(json.dumps({"ALERT": "nine distinct positive cubes", **f}), file=sys.stderr,
                                      flush=True)
                        rec["found"].extend(found)
            assert rec["equalities"] == c_equalities, (L, rec["equalities"], c_equalities)
            groups = []
            rec["end_offset"] = pos
            rec["seconds"] = round(time.time() - t0, 1)
            out.write(json.dumps(rec) + "\n")
            out.flush()
            print(json.dumps({k: rec[k] for k in ("L", "R", "sums", "crossings", "skipped_round11", "skipped_round12",
                                                   "completions", "seconds")}), flush=True)


def summarize_band(out_path, store_path, top, forms_out=None):
    """Totals of a --band-complete output, its primitive eight-cube forms (eight roots divided by their gcd)
    that are not in the store, and the primitive forms whose corners have the largest first non-cube prime
    (the C2 statistic; a scaled square says nothing more, since scaling by g removes the obstructions at the
    primes of g).  With forms_out, every new primitive form is written there as a store record."""
    known = set()
    with open(store_path) as fh:
        for line in fh:
            r = json.loads(line)
            roots = [x for row in r["square_roots"] for x in row if x is not None]
            g = 0
            for x in roots:
                g = math.gcd(g, x)
            known.add(tuple(sorted(x // g for x in roots)))
    tot = {"bands": 0, "sums": 0, "equalities": 0, "skipped_round11": 0, "skipped_round12": 0, "crossings": 0,
           "primitive": 0, "max_reps": 0, "max_diff_reps": 0,
           "completions": {"degenerate": 0, "corner_nonpositive": 0, "eight_cube": 0, "witness": 0}}
    first_L = last_R = None
    forms, prim = {}, {}
    with open(out_path) as fh:
        for line in fh:
            r = json.loads(line)
            tot["bands"] += 1
            first_L = r["L"] if first_L is None else first_L
            last_R = r["R"]
            for k in ("sums", "equalities", "skipped_round11", "skipped_round12", "crossings", "primitive"):
                tot[k] += r[k]
            tot["max_reps"] = max(tot["max_reps"], r["max_reps"])
            tot["max_diff_reps"] = max(tot["max_diff_reps"], r["max_diff_reps"])
            for k in r["completions"]:
                tot["completions"][k] += r["completions"][k]
            for f in r["found"]:
                if f["kind"] != "eight_cube":
                    print(json.dumps({"ALERT": f}), flush=True)
                    continue
                roots = [x for row in f["square_roots"] for x in row if x is not None]
                g = 0
                for x in roots:
                    g = math.gcd(g, x)
                key = tuple(sorted(x // g for x in roots))
                if key not in prim:
                    # the C2 statistic of the primitive form: scaling by g makes the corner divisible by g^3,
                    # which removes every obstruction at the primes of g
                    C0 = int(f["corner"]) // g ** 3
                    prim[key] = (first_noncube_prime(C0), C0, g, f)
                if key not in known and key not in forms:
                    forms[key] = f
    best = sorted(prim.values(), key=lambda t: (-t[0], t[1]))
    hist = {}
    for p0, _, _, _ in best:
        hist[p0] = hist.get(p0, 0) + 1
    tot.update(first_L=first_L, last_R=last_R, primitive_forms=len(prim), new_primitive_forms=len(forms),
               primitive_noncube_prime_histogram=sorted(hist.items()))
    print(json.dumps(tot), flush=True)
    for p0, C0, g, f in best[:top]:
        print(json.dumps({"primitive_noncube_prime": p0, "primitive_corner": str(C0), "scale": g,
                          "square_roots": f["square_roots"], "S": f["S"], "crossing": f["crossing"],
                          "new": tuple(sorted(x // g for x in (x for row in f["square_roots"] for x in row
                                                                if x is not None))) not in known}), flush=True)
    for key, f in sorted(forms.items(), key=lambda kv: int(kv[1]["S"]))[:top]:
        print(json.dumps({"new_form": list(key), "square_roots": f["square_roots"], "S": f["S"],
                          "noncube_prime": f["noncube_prime"], "crossing": f["crossing"]}), flush=True)
    if forms_out:
        with open(forms_out, "w") as fh:
            for key, f in sorted(forms.items(), key=lambda kv: int(kv[1]["S"])):
                g = 0
                for x in (x for row in f["square_roots"] for x in row if x is not None):
                    g = math.gcd(g, x)
                sq = [[x if x is None else x // g for x in row] for row in f["square_roots"]]
                fh.write(json.dumps({"source": "band_1e5_1e6_round13", "square_roots": sq,
                                     "corner": str(int(f["corner"]) // g ** 3), "S": str(int(f["S"]) // g ** 3),
                                     "noncube_prime": prim[key][0], "crossing": f["crossing"], "T": f["T"],
                                     "scale": g}) + "\n")


def run_per_s(S_list, x_chunk, max_chunks, out_path):
    """Chunked, resumable complete enumeration of x^3 + y^3 + z^3 = S (x < y < z): one record per x-range
    {"S", "x_from", "x_to", "triples"}; when x_to reaches x_max a final record {"S", "complete": true, ...}
    holds the counts and every 3 x 3 square formed by the triples (ALERT if one exists)."""
    chunks = {}
    finals = set()
    if os.path.exists(out_path):
        with open(out_path) as fh:
            for line in fh:
                if line.startswith("{"):
                    r = json.loads(line)
                    if r.get("complete"):
                        finals.add(r["S"])
                    elif "x_from" in r:
                        chunks.setdefault(r["S"], []).append(r)
    done_chunks = 0
    with open(out_path, "a") as out:
        for S in S_list:
            key = str(S)
            if key in finals:
                continue
            xmax = icbrt(S // 3)
            have = sorted(chunks.get(key, []), key=lambda r: r["x_from"])
            x = 1
            for r in have:
                assert r["x_from"] == x, (key, r["x_from"], x)
                x = r["x_to"] + 1
            while x <= xmax:
                if stopped() or (max_chunks and done_chunks >= max_chunks):
                    return
                t0 = time.time()
                tr, x_to, _ = per_s(S, x_chunk, x)
                rec = {"S": key, "x_from": x, "x_to": x_to, "triples": [list(t) for t in tr],
                       "seconds": round(time.time() - t0, 1)}
                out.write(json.dumps(rec) + "\n")
                out.flush()
                have.append(rec)
                done_chunks += 1
                x = x_to + 1
            triples = [tuple(t) for r in have for t in r["triples"]]
            sq = squares_from_triples(S, triples)
            for s in sq:
                print(json.dumps({"ALERT": "square from per-S enumeration", "S": key, "square": s}),
                      file=sys.stderr, flush=True)
            deg = {}
            for t in triples:
                for a in t:
                    deg[a] = deg.get(a, 0) + 1
            out.write(json.dumps({"S": key, "complete": True, "x_max": xmax, "triples": len(triples),
                                  "roots_in_two_or_more_triples": sum(1 for v in deg.values() if v >= 2),
                                  "max_degree": max(deg.values(), default=0), "squares": sq}) + "\n")
            out.flush()


def controls():
    import random
    rng = random.Random(1)
    # 1. diff_reps against brute force (every solution has min(g, h) <= sqrt(|d|/3) < 400)
    def brute_diff(d):
        out = []
        for m in range(1, 400):
            if d > 0 and is_cube(d + m ** 3):
                out.append((icbrt(d + m ** 3), m))
            if d < 0 and is_cube(m ** 3 - d):
                out.append((m, icbrt(m ** 3 - d)))
        return sorted(out)
    for _ in range(300):
        d = rng.choice([-1, 1]) * rng.randint(1, 3 * 10 ** 5)
        assert diff_reps(d) == brute_diff(d), d
    for d in (999, -999, 1729 - 8, 7 * 8 * 9 * 13):
        assert diff_reps(d) == brute_diff(d), d
    for g, h in ((12, 9), (10, 1), (1258, 1221), (394, 291)):
        assert (g, h) in diff_reps(g ** 3 - h ** 3)
    # 2. sum_reps against brute force and Ta(3)
    for _ in range(300):
        N = rng.randint(2, 4 * 10 ** 6)
        brute = sorted((y, z) for y in range(1, 160) for z in range(y, 160) if y ** 3 + z ** 3 == N)
        assert sum_reps(N) == brute, N
    assert sum_reps(87539319) == [(167, 436), (228, 423), (255, 414)]
    # 3. taxicab enumeration: primitive equalities with roots <= 4000 (witness_search_rectangle_product: 4,017)
    bounds = band_bounds(4000, 10 ** 7)
    prim = eq = 0
    for i in range(len(bounds) - 1):
        n, reps = band_equalities(bounds[i], bounds[i + 1], 4000)
        for N, rs in reps.items():
            for a in range(len(rs)):
                for b in range(a + 1, len(rs)):
                    eq += 1
                    (u, v), (w, z) = rs[a], rs[b]
                    prim += math.gcd(math.gcd(u, v), math.gcd(w, z)) == 1
    assert prim == 4017, prim
    # 4. the identity and the trivial completions of 1729 (all degenerate) and the round-7 eight-cube grid
    ngh, nfk, counts, found = complete(1, 12, 9, 10)
    assert (ngh, nfk) == (2, 2) and counts["degenerate"] == 4, (ngh, nfk, counts)
    ngh, nfk, counts, found = complete(333, 555, 74, 592)
    hit = [f for f in found if f["square_roots"] == [[None, 333, 555], [74, 1221, 394], [592, 291, 1258]]
           or f["square_roots"][1:] and sorted(x for row in f["square_roots"] for x in row if x) ==
           sorted([333, 555, 74, 592, 1221, 394, 291, 1258])]
    assert hit and hit[0]["kind"] == "eight_cube", found
    # 5. per-S enumeration against brute force on small S, and the pattern search on a degenerate square
    for S in (1 + 8 + 27, 4104 + 1, 87539319 + 8, 2 * 87539319, 5 ** 3 + 87539319, 10 ** 9 + 1729):
        tr, _, _ = per_s(S)
        n = icbrt(S) + 2
        brute = sorted((x, y, icbrt(S - x ** 3 - y ** 3)) for x in range(1, n) for y in range(x + 1, n)
                       if S - x ** 3 - y ** 3 > y ** 3 and is_cube(S - x ** 3 - y ** 3))
        assert sorted(tr) == brute, S
    print(json.dumps({"controls": "passed", "primitive_equalities_4000": prim, "equalities_4000": eq,
                      "eight_cube_control": hit[0]["square_roots"], "corner": hit[0]["corner"],
                      "S": hit[0]["S"]}), flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--controls", action="store_true")
    ap.add_argument("--crossings", type=int, default=0)
    ap.add_argument("--band-pairs", type=int, default=40_000_000)
    ap.add_argument("--max-bands", type=int, default=0)
    ap.add_argument("--taxicab", nargs="*")
    ap.add_argument("--per-s", nargs="*")
    ap.add_argument("--x-chunk", type=int, default=0)
    ap.add_argument("--max-chunks", type=int, default=0)
    ap.add_argument("--fresh", nargs=2, type=int, metavar=("B_SEED", "LAM_MAX"),
                    help="crossings of lam^3 T for high-multiplicity T (roots <= B_SEED) and Ta(3..6)")
    ap.add_argument("--lam-from", type=int, default=1)
    ap.add_argument("--seeds", type=int, default=0, help="extract the sums with >= 3 representations, roots <= B")
    ap.add_argument("--fresh2", nargs=2, metavar=("SEEDS_JSONL", "LAM_MAX"),
                    help="non-homothetic lam^3 T crossings for the seeds of a --seeds output")
    ap.add_argument("--block", type=int, default=500)
    ap.add_argument("--max-blocks", type=int, default=0)
    ap.add_argument("--band-complete", metavar="BAND_FILE",
                    help="complete the crossings of a witness_fixed_sum_band output (with --nlo, --nhi)")
    ap.add_argument("--nlo", type=int, default=100000)
    ap.add_argument("--nhi", type=int, default=1000000)
    ap.add_argument("--max-seconds", type=float, default=0)
    ap.add_argument("--seeds-file", default="witness_fixed_sum.seeds_100000.jsonl")
    ap.add_argument("--fresh2-file", default="witness_fixed_sum.fresh2.jsonl")
    ap.add_argument("--summarize-band", metavar="OUT_JSONL", help="totals, new primitive eight-cube forms and the "
                    "largest first non-cube primes of a --band-complete output")
    ap.add_argument("--store", default="witness_fixed_sum.eight_cube.jsonl")
    ap.add_argument("--top", type=int, default=20)
    ap.add_argument("--forms-out", help="--summarize-band: write every new primitive eight-cube form here")
    ap.add_argument("--out", default="-")
    args = ap.parse_args()
    if args.controls:
        controls()
        return
    if args.band_complete:
        run_band_complete(args.band_complete, args.nlo, args.nhi, args.out, args.max_seconds, args.seeds_file,
                          args.fresh2_file)
        return
    if args.summarize_band:
        summarize_band(args.summarize_band, args.store, args.top, args.forms_out)
        return
    if args.crossings:
        run_crossings(args.crossings, args.band_pairs, args.out, args.max_bands)
        return
    if args.fresh:
        run_fresh(args.fresh[0], args.fresh[1], args.out, args.lam_from)
        return
    if args.seeds:
        run_seeds(args.seeds, args.out, args.max_bands)
        return
    if args.fresh2:
        run_fresh2(args.fresh2[0], int(args.fresh2[1]), args.block, args.out, args.max_blocks)
        return
    if args.taxicab:
        out = open(args.out, "a") if args.out != "-" else sys.stdout
        for Ns in args.taxicab:
            N = int(Ns)
            t0 = time.time()
            reps = sum_reps(N)
            rec = process_equalities({N: reps}, None, f"T={N}")
            rec.update(T=str(N), reps=reps, seconds=round(time.time() - t0, 1))
            out.write(json.dumps(rec) + "\n")
            out.flush()
        return
    if args.per_s:
        run_per_s([int(x) for x in args.per_s], args.x_chunk or 10 ** 9, args.max_chunks, args.out)
        return


if __name__ == "__main__":
    main()
