"""One bounded pilot using existing crossing tables. Run from semi-magic-compute."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
from pathlib import Path
import json

SRC = Path("src")
SMALL = "witness_fixed_sum.band_ctrl4000.txt"
LARGE = "witness_fixed_sum.band_ctrl100000.txt"
RECTS = ("witness_search_rectangle_product.r4000.jsonl",
         "witness_search_rectangle_product.seeds.jsonl")
EXAMPLES = "witness_fixed_sum.eight_cube.jsonl"
LABELS = ("a", "b", "c", "d", "ab", "cd", "ac", "bd", "abcd")


def rectangle(a, e, b, c):
    if b < a:
        a, e, b, c = b, c, a, e
    assert 0 < a < b <= c < e and a**3 + e**3 == b**3 + c**3
    g = gcd(a, b, c, e)
    return (a // g, b // g, c // g, e // g)


def root_ratio(roots):
    a, b, c, e = roots
    return Q(b*c, a*e)


def sum_table(name, counters, digests, raw=None):
    digest = sha256()
    with (SRC / name).open("rb") as handle:
        for line in handle:
            digest.update(line)
            if line.startswith(b"#"):
                continue
            n, m, *roots = map(int, line.split())
            assert len(roots) == 2*m
            pairs = list(zip(roots[::2], roots[1::2]))
            assert pairs == sorted(set(pairs))
            assert all(0 < a <= b and a**3 + b**3 == n for a, b in pairs)
            counters[name + " sums"] += 1
            for (a,e), (b,c) in combinations(pairs, 2):
                counters[name + " equalities"] += 1
                if raw is not None:
                    raw.add((a,b,c,e))
                yield rectangle(a,e,b,c)
    digests[name] = digest.hexdigest()


def json_table(name, field, counters, digests):
    digest = sha256()
    with (SRC / name).open("rb") as handle:
        for line in handle:
            digest.update(line)
            counters[name + " rows"] += 1
            yield rectangle(*json.loads(line)[field])
    digests[name] = digest.hexdigest()


def eight_cube_examples(counters, digests):
    digest = sha256()
    with (SRC / EXAMPLES).open("rb") as handle:
        for line in handle:
            digest.update(line)
            rec = json.loads(line)
            m = rec["square_roots"]
            mv = [[int(rec["corner"]) if x is None else x**3 for x in row] for row in m]
            grid = [[m[(2*j+i+1)%3][(i+j)%3] for j in range(3)] for i in range(3)]
            vals = [[mv[(2*j+i+1)%3][(i+j)%3] for j in range(3)] for i in range(3)]
            isort = sorted(range(3),key=lambda i: vals[i][0])
            jsort = sorted(range(3),key=lambda j: vals[0][j])
            assert all(vals[i][j]+vals[0][0] == vals[i][0]+vals[0][j]
                       for i in range(3) for j in range(3))
            counters[EXAMPLES + " squares"] += 1
            yield rec.get("crossing"), [[grid[i][j] for j in jsort] for i in isort]
    digests[EXAMPLES] = digest.hexdigest()


def cube_root(n):
    assert n > 0
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while hi - lo > 1:
        m = (lo + hi)//2
        if m**3 <= n:
            lo = m
        else:
            hi = m
    if lo**3 == n:
        return lo
    if hi**3 == n:
        return hi
    return None


def rational_cube_root(x):
    if x <= 0:
        return None
    n, d = cube_root(x.numerator), cube_root(x.denominator)
    return Q(n,d) if n is not None and d is not None else None


def strip_shape(pairs):
    (x,y), (u,z), (v,w) = pairs
    assert 0 < x < u < v and y**3-x**3 == z**3-u**3 == w**3-v**3 > 0
    return (1-(x/y)**3, 1-(x/u)**3, 1-(x/v)**3)


def shape_ratios(shape):
    k,v,w = shape
    assert 0 < k < 1 and 0 < v < w < 1
    a,ab,ac,t = (1/rational_cube_root(x) for x in (1-k*v,1-k*w,1-v,1-w))
    b,c = ab/a, ac/a
    d = t/(ab*c)
    ratios = (a,b,c,d,ab,t/ab,ac,t/ac,t)
    assert all(q > 1 for q in ratios)
    return dict(zip(LABELS, ratios))


def seed_shapes(raw, examples, witnesses, counters):
    pairs_by_gap = defaultdict(set)
    for a,b,c,e in raw:
        for x,y in ((b,c),(c,b)):
            gap = x**3-a**3
            pairs_by_gap[gap].update(((a,x),(y,e)))
    shapes = {}
    for group in pairs_by_gap.values():
        for triple in combinations(sorted(group), 3):
            counters["integer gap triples"] += 1
            pairs = tuple(tuple(Q(x) for x in p) for p in triple)
            shapes.setdefault(strip_shape(pairs), pairs)
    counts_before = len(shapes)
    for crossing, grid in examples:
        if crossing is not None:
            rect = rectangle(*crossing)
            witnesses[root_ratio(rect)].add(rect)
        for orientation in (grid, list(zip(*grid))):
            for upper, lower in combinations(orientation,2):
                pairs = tuple((Q(x),Q(y)) for x,y in zip(upper,lower) if x is not None and y is not None)
                if len(pairs) == 3:
                    counters["eight-cube marked strips"] += 1
                    shapes.setdefault(strip_shape(pairs),pairs)
                elif len(pairs) == 2:
                    (a,c),(b,e) = pairs
                    rect = rectangle(int(a),int(e),*sorted((int(b),int(c))))
                    witnesses[root_ratio(rect)].add(rect)
    counters["new shapes from eight-cube strips"] = len(shapes) - counts_before
    for pairs in (
        ((Q(17,76),Q(73,76)),(Q(1,2),Q(1)),(Q(628,183),Q(1265,366))),
        ((Q(80551736470297,5359515389346*38),Q(201766020386113,5359515389346*38)),
         (Q(17,38),Q(1)),(Q(73,38),Q(2))),
    ):
        shapes.setdefault(strip_shape(pairs), pairs)
    for pairs in shapes.values():
        for (a,b),(c,e) in combinations(pairs, 2):
            den = lcm(*(x.denominator for x in (a,b,c,e)))
            first,second = sorted(((int(den*a),int(den*e)), tuple(sorted((int(den*b),int(den*c))))))
            rect = rectangle(*first, *second)
            witnesses[root_ratio(rect)].add(rect)
    return shapes


def join_shapes(catalog, counters):
    """Cover every ordered shape with a,b,c,ab,ac in this finite catalog."""
    mod = 2**61-1
    assert all(q.denominator % mod for q in catalog)
    residue = lambda q: q.numerator * pow(q.denominator, -1, mod) % mod
    indexed = sorted((q, residue(q)) for q in catalog)
    residues = {h for _,h in indexed}
    short = {}
    for i, (q,h) in enumerate(indexed):
        for r,j in indexed[i:]:
            if h*j % mod in residues and q*r in catalog:
                counters["multiplicative unordered pairs"] += 1
                short.setdefault(q, set()).add(q*r)
                short.setdefault(r, set()).add(q*r)
    counters["possible anchors a"] = len(short)
    complement = {x: 1-1/x**3 for x in catalog}
    for a, ends in short.items():
        for ab, ac in combinations_with_replacement(sorted(ends), 2):
            counters["anchor triples modulo transpose"] += 1
            wa = complement[a]
            wab, vac = complement[ab], complement[ac]
            w = wab*vac/wa
            if w >= 1 or rational_cube_root(1-w) is None:
                continue
            counters["interior anchor triples modulo transpose"] += 1
            yield (wa/vac, vac, w)
            if ab != ac:
                yield (wa/wab, wab, w)


def scale_checks(shape, root_sets):
    k,v,w = shape
    for a,b,c,e in root_sets:
        for x in {b,c}:
            h = (1-Q(a,x)**3)/v
            if 1 < h < min(1/v,1/w) and all(
                rational_cube_root(x) is not None for x in (1-1/h,1-k/h,1-h*v,1-h*w)
            ):
                yield h


def main():
    counts = Counter()
    digests = {}
    raw = set()
    small = set(sum_table(SMALL, counts, digests, raw))
    catalog = {root_ratio(r) for r in small}
    counts["small primitive rectangles"] = len(small)
    counts["small ratio labels"] = len(catalog)
    witnesses = defaultdict(set)
    for r in small:
        witnesses[root_ratio(r)].add(r)
    shapes = seed_shapes(raw, eight_cube_examples(counts,digests), witnesses, counts)
    counts["distinct marked shapes"] = len(shapes)
    for shape in join_shapes(catalog, counts):
        shapes.setdefault(shape, None)
    counts["distinct shapes from seeds and join"] = len(shapes)
    rows = {s: shape_ratios(s) for s in shapes}
    wanted = {q for row in rows.values() for q in row.values()}
    counts["distinct target ratio labels"] = len(wanted)
    print(json.dumps({"prelookup": counts},sort_keys=True), flush=True)
    for rects in [
        sum_table(LARGE, counts, digests),
        *(json_table(name,"rect",counts,digests) for name in RECTS),
    ]:
        for r in rects:
            q = root_ratio(r)
            if q in wanted:
                witnesses[q].add(r)
    scores = Counter()
    small_scores = Counter()
    best_score = 0
    best = []
    for shape,labels in rows.items():
        score = sum(q in witnesses for q in labels.values())
        small_score = sum(q in catalog for q in labels.values())
        scores[score] += 1
        small_scores[small_score] += 1
        scales = list(scale_checks(shape,witnesses.get(labels["a"],())))
        if scales or score >= best_score:
            record = {
                "shape": [str(q) for q in shape],
                "mark": shapes[shape],
                "found": {label: [str(q), min(witnesses[q])] for label,q in labels.items() if q in witnesses},
                "missing": {label: str(q) for label,q in labels.items() if q not in witnesses},
                "h": scales,
            }
            if record["h"]:
                print(json.dumps({"OFFICIAL_CANDIDATE": record},default=str),flush=True)
            if score < best_score:
                continue
            if score > best_score:
                best = []
                best_score = score
            best.append(record)
    print(json.dumps({"counts": counts, "sha256": digests, "scores": scores,
                      "small_scores": small_scores, "best_score": best_score,
                      "best_count": len(best)},sort_keys=True),flush=True)
    for record in sorted(best,key=lambda r: (max(len(x) for x in r["shape"]),r["shape"])):
        print(json.dumps({"best": record},default=str),flush=True)


if __name__ == "__main__":
    main()
