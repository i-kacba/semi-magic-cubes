#!/usr/bin/env python3
"""Generate and run exact or finite-field Singular calculations in this directory.

A system is six characters in R01 R02 R12 C01 C02 C12 order.
Use . for absent, a for all, and 0,1,2 for the exceptional position.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, permutations, product
from pathlib import Path
import os
import subprocess
import time

ROOT = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(3), 2))
TYPES = "012a"
CUBICS = tuple(
    f"x{i}{j}^3+x00^3-x{i}0^3-x0{j}^3"
    for i, j in product((1, 2), repeat=2)
)
VARIABLES = tuple(f"x{i}{j}" for i, j in product(range(3), repeat=2))
ORDER = ("x11", "x12", "x21", "x22", "x01", "x02", "x10", "x20", "x00")
# Cube differences reduce to 24 different linear forms in the five free cubes.
# One representative suffices for differences entirely within one row/column.
DIFFERENCES = tuple(sorted((
    f"{a}^3-{b}^3"
    for a, b in combinations(VARIABLES, 2)
    if (a[1] != b[1] and a[2] != b[2])
    or (a[1] == b[1] == "0")
    or (a[2] == b[2] == "0")
), key=lambda f: (f[1] != f[7] and f[2] != f[8], f)))


def group_actions():
    for row, col, transpose in product(
        permutations(range(3)), permutations(range(3)), (0, 1)
    ):
        gaps, types = [], []
        for axis, pair in product(range(2), PAIRS):
            parallel, perpendicular = (row, col) if axis == 0 else (col, row)
            edge = tuple(sorted(parallel[i] for i in pair))
            gaps.append(3 * (axis ^ transpose) + PAIRS.index(edge))
            types.append(str(perpendicular[0]) + str(perpendicular[1]) + str(perpendicular[2]) + "a")
        yield tuple(gaps), tuple(types)


ACTIONS = tuple(group_actions())


def orbit(word):
    for gaps, types in ACTIONS:
        image = list("......")
        for idx, token in enumerate(word):
            if token != ".":
                image[gaps[idx]] = types[idx][TYPES.index(token)]
        yield "".join(image)


def representatives(count):
    seen = set()
    for gap_indices in combinations(range(6), count):
        for labels in product(TYPES, repeat=count):
            letters = list("......")
            for idx, token in zip(gap_indices, labels):
                letters[idx] = token
            word = "".join(letters)
            if word in seen:
                continue
            images = set(orbit(word))
            seen.update(images)
            yield min(images), len(images)


def secant(gap, token):
    r, s = PAIRS[gap % 3]
    if gap < 3:
        points = [(f"x{r}{j}", f"x{s}{j}") for j in range(3)]
    else:
        points = [(f"x{i}{r}", f"x{i}{s}") for i in range(3)]
    if token == "a":
        (a, b), (c, d), (e, f) = points
        return f"({c}-{a})*({f}-{b})-({d}-{b})*({e}-{a})"
    k = int(token)
    i, j = [idx for idx in range(3) if idx != k]
    (a, b), (c, d), (e, f) = points[i], points[j], points[k]
    return f"({c}-{a})*({e}+{b})-({d}-{b})*({f}+{a})"


def equations(word):
    return (*CUBICS, *(secant(i, t) for i, t in enumerate(word) if t != "."))


def incompatible_all(word):
    return word[:3].count("a") >= 2 or word[3:].count("a") >= 2


def source(word, prime, mode, algorithm, exclusive=False, extra=()):
    variables = ','.join(ORDER)
    eqs = ','.join((*equations(word), *extra))
    missing = (secant(i, t) for i, gap in enumerate(word) if gap == '.' for t in TYPES)
    boundary = ','.join((*DIFFERENCES, *VARIABLES, *(missing if exclusive else ())))
    basis = f"""
ring r={prime},({variables}),dp;
LIB "customstd.lib";
LIB "elim.lib";
option(redSB);
option(noredefine);
ideal I={eqs};
ideal boundary={boundary};
"""
    if algorithm == "factor":
        basis += """
list branches=facstd(I,boundary);
"BRANCHES",size(branches),timer;
"""
    else:
        basis += """
ideal initial=slimgb(I);
"INITIAL",dim(initial)-1,mult(initial),size(initial),timer;
list branches=initial;
"""
    basis += """
ideal G=1;
ideal H;
poly b;
for (int j=1;j<=size(branches);j++)
{
    H=branches[j];
    attrib(H,"isSB",1);
    for (int i=1;i<=size(boundary);i++)
    {
        if (H[1]==1) { break; }
        b=reduce(boundary[i],H);
        if (b==0) { H=ideal(1); break; }
        H=sat(H,ideal(b));
    }
    if (H[1]!=1) { G=std(intersect(G,H)); }
}
if (G[1]==1) { "RESULT",-1,0,1,timer; }
else { "RESULT",dim(G)-1,mult(G),size(G),timer; }
"""
    if mode == "basis":
        basis += 'if (G[1]!=1) { "BASIS"; G; }\n'
    if mode in ("points", "decomp", "genus", "absolute"):
        basis += 'LIB "primdec.lib";\n'
    if mode == "points":
        basis += """
if (dim(G)==1)
{
    // All nondegenerate points lie in x00=1.
    ideal A=std(G+ideal(x00-1));
    list P=minAssGTZ(A);
    for (int j=1;j<=size(P);j++)
    {
        ideal H=std(P[j]);
        "FIELD_DEGREE",mult(H);
        "CLOSED_POINT_BASIS"; H;
    }
}
"""
    if mode in ("decomp", "genus"):
        if mode == "genus":
            basis += 'LIB "normal.lib";\n'
        basis += """
if (G[1]!=1)
{
    list P=minAssGTZ(G);
    for (int j=1;j<=size(P);j++)
    {
        ideal H=std(P[j]);
        "COMPONENT",j,dim(H)-1,mult(H),size(H),timer;
        H;
        if (dim(H)==2) { "HILBERT",j,hilbPoly(H); }
"""
        if mode == "genus":
            basis += '        if(dim(H)==2) { "GENUS",j,genus(H),timer; }\n'
        basis += '    }\n}\n'
    if mode == "absolute":
        basis += """
if (G[1]!=1)
{
    def absolutering=absPrimdecGTZ(G);
    setring absolutering;
    "ABSOLUTE";
    absolute_primes;
}
"""
    return basis + 'quit;\n'


def run(job, mode, seconds, executable, algorithm, exclusive, extra):
    word, prime = job
    label = f"{prime}-{mode}-{algorithm}"
    if exclusive:
        label += "-exclusive"
    if extra:
        label += "-extra"
    folder = ROOT / "runs" / label
    folder.mkdir(parents=True, exist_ok=True)
    program = folder / f"{word}.sing"
    output = folder / f"{word}.log"
    result = folder / f"{word}.status"
    if result.exists() and result.read_text().startswith("OK"):
        return
    program.write_text(source(word, prime, mode, algorithm, exclusive, extra))
    start = time.monotonic()
    with output.open("w") as log:
        proc = subprocess.run(
            ["timeout", "--kill-after=3", str(seconds), "nice", "-n", "19",
             "stdbuf", "-oL", executable, "-q", str(program)],
            cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
        )
    lines = output.read_text().splitlines()
    summary = next((line for line in lines if line.startswith("RESULT ")), "-")
    error = any(line.lstrip().startswith("?") for line in lines)
    status = "OK" if proc.returncode == 0 and summary != "-" and not error else f"OPEN({proc.returncode})"
    result.write_text(f"{status} {time.monotonic()-start:.3f}s {summary}\n")
    print(f"{prime} {word} {result.read_text().strip()}", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, nargs="+", default=[3, 4, 5, 6])
    parser.add_argument("--prime", type=int, nargs="+", default=[0])
    parser.add_argument("--mode", choices=["dims", "basis", "points", "decomp", "genus", "absolute"], default="dims")
    parser.add_argument("--word", nargs="+")
    parser.add_argument("--seconds", type=int, default=1200)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    parser.add_argument("--singular", default=os.environ.get("SINGULAR", str(ROOT / "singular-local")))
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--algorithm", choices=["factor", "slim"], default="factor")
    parser.add_argument("--include-incompatible-all", action="store_true")
    parser.add_argument("--exclusive", action="store_true", help="saturate by quadric equations of every unselected gap")
    parser.add_argument("--extra", nargs="+", default=[], help="extra equations for a single explicit --word")
    args = parser.parse_args()
    if args.mode == "absolute" and args.prime != [0]:
        parser.error("--mode absolute requires --prime 0")
    if args.extra and (not args.word or len(args.word) != 1):
        parser.error("--extra requires a single --word")
    words = sorted(entry for n in args.count for entry in representatives(n))
    if args.list:
        for word, size in words:
            print(word, size)
        return
    selected = args.word or [word for word, _ in words]
    if not args.include_incompatible_all:
        selected = [word for word in selected if not incompatible_all(word)]
    selected.sort(key=lambda word: (word.count("."), word.count("a"), word))
    jobs = list(product(selected, args.prime))
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        list(executor.map(lambda job: run(job, args.mode, args.seconds, args.singular, args.algorithm, args.exclusive, args.extra), jobs))


if __name__ == "__main__":
    main()
