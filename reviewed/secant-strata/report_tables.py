#!/usr/bin/env python3
"""Read recorded Gröbner calculations and exhaustive finite-field point counts."""
from collections import Counter
from itertools import product
from pathlib import Path
import re

from strata import TYPES, orbit, representatives
from quadric_closure import linear_closure

ROOT = Path(__file__).resolve().parent
RESULT = re.compile(r'^RESULT (-?\d+) (\d+) (\d+) (\d+)$', re.M)
COMPONENT = re.compile(r'^COMPONENT (\d+) (\d+) (\d+) (\d+) (\d+)$', re.M)
FIELD = re.compile(r'^FIELD_DEGREE (\d+)$', re.M)
GENUS = re.compile(r'^GENUS (\d+) (-?\d+) (\d+)$', re.M)


def read_calculations():
    results = {}
    for folder in sorted((ROOT / "runs").iterdir()):
        if not folder.is_dir() or folder.name.endswith("-extra"):
            continue
        char, mode, *_ = folder.name.split("-")
        for log in folder.glob("*.log"):
            s = log.read_text()
            match = RESULT.search(s)
            if not match or re.search(r'^\s*\?', s, re.M):
                continue
            dim, degree, _, _ = map(int, match.groups())
            empty = degree == 0 and dim < 0
            status_path = log.with_suffix(".status")
            complete = status_path.exists() and status_path.read_text().startswith("OK")
            if status_path.exists() and 'OPEN(127)' in status_path.read_text():
                continue
            comps = tuple((int(i), int(d), int(m)) for i, d, m, _, _ in COMPONENT.findall(s))
            gen = tuple((int(i), int(g)) for i, g, _ in GENUS.findall(s) if int(g) >= 0)
            result = (dim, degree, empty, complete, comps, gen, log.relative_to(ROOT))
            key = (int(char), log.stem, folder.name.endswith("-exclusive"))
            score = (complete, len(comps), len(gen), mode != "dims")
            if key not in results or score > results[key][0]:
                results[key] = (score, result)
    return {key: result for key, (_, result) in results.items()}


def finite_counts(path):
    if not path.is_file():
        return {}, Counter()
    fields = Counter()
    tally = Counter()
    for line in path.read_text().splitlines():
        bits, n, *_ = map(int, line.split())
        types = [[t for i, t in enumerate(TYPES) if bits >> (4*j+i) & 1] for j in range(6)]
        k = sum(bool(t) for t in types)
        fields[k] += n
        for selected in product(*[('.', *t) for t in types]):
            if selected.count('.') <= 3:
                word = ''.join(selected)
                tally[word] += n
                if k == 3:
                    tally[word, "exclusive"] += n
    return tally, fields


def analytically_empty(word):
    closure = linear_closure(word)
    return any(sum(t == "a" and g // 3 == axis for g, t in closure) >= 2 for axis in (0, 1))


def implied_systems(words):
    canonical = {}
    systems = {}
    for word, _ in words:
        closure = linear_closure(word)
        available = [tuple(t for g, t in closure if g == i) for i in range(6)]
        implied = set()
        for selected in product(*[(".", *types) for types in available]):
            if selected.count(".") > 3:
                continue
            w = ''.join(selected)
            if w not in canonical:
                canonical[w] = min(orbit(w))
            implied.add(canonical[w])
        systems[word] = implied - {word}
    return systems


def proved_emptiness(words, results, systems):
    proofs = {word: "empty (Viète)" for word, _ in words if analytically_empty(word)}
    for word, _ in words:
        result = results.get((0, word, False))
        if result and result[2]:
            proofs[word] = f"[empty]({result[-1]})"
    while True:
        inferred = {}
        for word, _ in words:
            if word in proofs:
                continue
            known_empty = systems[word] & proofs.keys()
            if known_empty:
                representative = min(known_empty)
                inferred[word] = f"empty (implies `{representative}`)"
        if not inferred:
            return proofs
        proofs.update(inferred)


def format_result(result):
    if result is None:
        return "—"
    dim, degree, empty, complete, comps, genus, path = result
    if empty:
        return f"[empty]({path})"
    label = f"{dim}/{degree}"
    if comps:
        label += " [" + ",".join(f"{d}/{m}" for _, d, m in comps) + "]"
    if genus:
        label += " g=" + ",".join(str(g) for _, g in genus)
    if not complete:
        label += "*"
    return f"[{label}]({path})"


def main():
    words = [entry for k in range(3, 7) for entry in sorted(representatives(k))]
    results = read_calculations()
    systems = implied_systems(words)
    proofs = proved_emptiness(words, results, systems)
    fields = {}
    for p in (101, 103):
        for case in ("points", "genuine"):
            data, counts = finite_counts(ROOT / f"finite-{case}-{p}.txt")
            fields[p, case] = data
            if counts:
                print(f"<!-- p={p} {case} exact gap counts {dict(sorted(counts.items()))} -->")
    for p in (101, 103):
        for mode in ("points", "genuine"):
            tally = fields[p, mode]
            for w, _ in words:
                assert all(tally.get(v, 0) == tally.get(w, 0) for v in orbit(w)), (p, mode, w)
    print(f"<!-- algebraic emptiness proven for {len(proofs)} inclusive systems -->")
    conic_words = {".0022.", ".00220", "001001"}
    for k in range(3, 7):
        print(f"\n### {k} selected gaps\n")
        print("| Representative | Orbit size | Exact over Q | Q points | Mod 101 | Mod 103 | Field points 101, 103 | Genuine 101, 103 |")
        print("| --- | ---: | --- | ---: | --- | --- | ---: | ---: |")
        for word, size in words:
            if word.count(".") != 6-k:
                continue
            exact = proofs.get(word) or format_result(results.get((0, word, False)))
            if exact == "—":
                bounds = [(results[0, w, False][0], w) for w in systems[word] if (0, w, False) in results]
                if bounds:
                    dim, subset = min(bounds)
                    exact = f"dim ≤ {dim} (implies `{subset}`)"
            rational = "0" if word in proofs or word in conic_words else "—"
            log_path = ROOT / "runs" / "0-points-factor" / f"{word}.log"
            status_path = log_path.with_suffix(".status")
            if status_path.is_file() and status_path.read_text().startswith("OK"):
                log = log_path.read_text()
                if FIELD.search(log):
                    rational = f"[{FIELD.findall(log).count('1')}]({log_path.relative_to(ROOT)})"
            if word in conic_words:
                exact = "[1/6, three conics](runs/0-absolute-factor/.0022..log)"
            if k == 3:
                extra = any(word[g] == "." for g, _ in linear_closure(word))
                if extra and word not in proofs:
                    exact += ", exactly 3 empty"
                    rational = "0"
                if word == "..011.":
                    exact = "[exactly 3, 2/36, two degree-18 surfaces](runs/0-basis-factor-exclusive/..011..log)"
                elif (0, word, True) in results:
                    exact += ", exactly 3 " + format_result(results[0, word, True])
            mods = [format_result(results.get((p, word, False))) for p in (101, 103)]
            if k == 3:
                for i, p in enumerate((101, 103)):
                    if (p, word, True) in results:
                        mods[i] += ", exactly 3 " + format_result(results[p, word, True])
            def point_text(mode):
                return ", ".join(str(fields[p, mode].get(word, 0)) if fields[p, mode] else "—" for p in (101, 103))
            print(f"| `{word}` | {size} | {exact} | {rational} | {mods[0]} | {mods[1]} | {point_text('points')} | {point_text('genuine')} |")


if __name__ == "__main__":
    main()
