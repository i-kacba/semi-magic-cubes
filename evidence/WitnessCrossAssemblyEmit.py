#!/usr/bin/env python3
"""Export the exact normalized catalogue, arm references and residue tables."""

from itertools import product
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCrossAssembly import PAIRS, Q, MODULI, CUBES, axis_sets, bands, inputs, rects


def lean_list(items):
    items = list(items)
    if not items:
        return "[]"
    return "(" + " ++\n".join("[\n" + ",\n".join(items[i:i+24]) + "\n]"
                              for i in range(0,len(items),24)) + ")"


def rat(x):
    return f"ratio {x.numerator} {x.denominator}"


def key(items):
    return "(" + ",".join(map(rat,items)) + ")"


def fingerprint(values):
    p = 1000003
    return sum((x.numerator % p + p*(x.denominator % p))*p**(2*i) for i,x in enumerate(values))


def encode(pair):
    return "packed " + lean_list(str(sum(
        residue << (8*i) for i,residue in enumerate(
            pow(v,3,m) for a in pair for v in (a.numerator,a.denominator))))
        for m in MODULI)


def gridkey(g):
    return tuple(x or Q(0) for row in g for x in row)


def rectkey(k):
    return k[0][1],k[1][0],k[1][1]


def bandkey(b):
    return tuple(x for row in b for x in row)[1:]


def main():
    old,new = inputs()
    shapes = sorted({rectkey(k) for g in new for k,_,_ in rects(g)})
    before = sorted({rectkey(k) for g in old for k,_,_ in rects(g)})
    shape_ids = {k:i for i,k in enumerate(shapes)}
    older_bands = sorted({bandkey(k) for g in old for k in bands(g)})
    fresh_bands = sorted({bandkey(k) for g in new for k in bands(g)})
    arms = sorted({v for g in new for _,r,c in rects(g) for v in (r,c) if v is not None})
    arm_ids = {v:i+1 for i,v in enumerate(arms)}
    tags = [
        (i,shape_ids[rectkey(k)],arm_ids.get(r,0),arm_ids.get(c,0))
        for i,g in enumerate(sorted(new,key=gridkey)) for k,r,c in rects(g)
    ]
    axes = axis_sets(new)
    groups = [(sorted(axes[i,j,0,w]),sorted(axes[i,j,1,w]))
              for (i,j),w in product(PAIRS,(Q(1,2),Q(1,3)))]
    header = "\n".join((
        "import WitnessCrossAssembly",
        "",
        "/-! Exact normalized keys and packed residue records for R57. -/",
        "",
        "namespace OMA.WitnessCrossAssembly.Data",
        "open OMA.WitnessIndependentAxes (Key Code Mask)",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 8192",
        "",
        "def ratio (n d : ℕ) : ℚ := (n : ℚ) / d",
        "def packed (L : List ℕ) : Code := L.map fun n =>",
        "  ((((n % 256 : ℕ) : ℤ),((n / 256 % 256 : ℕ) : ℤ)),",
        "   (((n / 65536 % 256 : ℕ) : ℤ),((n / 16777216 % 256 : ℕ) : ℤ)))",
        "",
    ))
    defs = [
        ("oldRectangles","List (ℚ × ℚ × ℚ)",lean_list(key(k) for k in before)),
        ("newRectangles","List (ℚ × ℚ × ℚ)",lean_list(key(k) for k in shapes)),
        ("oldBands","List (List ℚ)",lean_list("["+ ",".join(map(rat,k))+"]" for k in older_bands)),
        ("newBands","List (List ℚ)",lean_list("["+ ",".join(map(rat,k))+"]" for k in fresh_bands)),
        ("oldRectangleCodes","List ℕ",str(list(map(fingerprint,before)))),
        ("newRectangleCodes","List ℕ",str(list(map(fingerprint,shapes)))),
        ("oldBandCodes","List ℕ",str(list(map(fingerprint,older_bands)))),
        ("newBandCodes","List ℕ",str(list(map(fingerprint,fresh_bands)))),
        ("arms","List Key",lean_list(key(k) for k in arms)),
        ("records","List Record",lean_list("⟨"+",".join(map(str,row))+"⟩" for row in tags)),
        ("masks","List Mask",lean_list(f"({m},{sum(1<<r for r in CUBES[m])})" for m in MODULI)),
        ("axisGroups","List (List Key × List Key)",
         lean_list("("+lean_list(map(key,a))+","+lean_list(map(key,b))+")" for a,b in groups)),
    ]
    for i,(a,b) in enumerate(groups):
        defs.append((f"codeLeft{i}","List Code",lean_list(map(encode,a))))
        defs.append((f"codeRight{i}","List Code",lean_list(map(encode,b))))
    defs.append(("codeGroups","List (List Code × List Code)",
                 lean_list(f"(codeLeft{i},codeRight{i})" for i in range(len(groups)))))
    content = "\n\n".join(f"def {name} : {kind} := {value}" for name,kind,value in defs)
    Path('WitnessCrossAssemblyData.lean').write_text(header+"\n"+content+"\n\nend OMA.WitnessCrossAssembly.Data\n")


if __name__ == '__main__':
    set_int_max_str_digits(0)
    main()
