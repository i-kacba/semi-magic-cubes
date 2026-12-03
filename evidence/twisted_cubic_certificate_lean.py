"""Convert exact Singular lift data to sparse Lean certificate modules."""

import argparse
from collections import defaultdict
from fractions import Fraction
import itertools
from math import lcm
from pathlib import Path
import re

from twisted_cubic_certificate_probe import PATS, TARGETS, equations, singular, X, Y

VARIABLES = ("x1", "x2", "x3", "y1", "y2", "y3")
VARS = " ".join(VARIABLES)
PTS = "x1 y1 x2 y2 x3 y3"
AT = "(" + ",".join(VARIABLES) + ")"
MOD = "TwistedCubicSparseCertificate"
ROOT = "OMA.SemiMagicCubes"


def terms(expr):
    """Parse Singular's expanded rational monomial syntax without CAS evaluation."""
    out = []
    for sign, body in re.findall(r"([+-]?)([^+-]+)", expr.replace(" ", "")):
        atoms = body.split("*")
        coef = Fraction(1 if sign != "-" else -1)
        powers = [0]*len(VARIABLES)
        for atom in atoms:
            if re.fullmatch(r"\d+(?:/\d+)?", atom):
                coef *= Fraction(atom)
                continue
            name, *power = atom.split("^")
            powers[VARIABLES.index(name)] += int(power[0]) if power else 1
        if coef:
            out.append((tuple(powers), coef))
    return out


def term_data(rows, scale=1):
    out = []
    for exps, a in rows:
        integer = scale*a
        assert integer.denominator == 1
        out.append(f"(({','.join(map(str,exps))}),{integer.numerator})")
    blocks = [out[j:j+48] for j in range(0, len(out), 48)]
    if not blocks:
        return "[]"
    if len(blocks) == 1:
        return "[" + ",".join(blocks[0]) + "]"
    return "List.flatten [\n  " + ",\n  ".join("["+",".join(a)+"]" for a in blocks) + "]"


def groups(rows, slots):
    groups = defaultdict(list)
    for exps, coefficient in rows:
        digest = sum(e*w for e, w in zip(exps, (1, 5, 11, 23, 41, 79))) % slots
        groups[digest].append((exps, coefficient))
    return groups


def data(rows, slots):
    return "[\n" + ",\n".join(f"  ({key},{term_data(group)})"
                                for key, group in sorted(groups(rows, slots).items())) + "]"


def leanfactor(i, j):
    a = lambda k: str(X[k])
    b = lambda k: str(Y[k])
    return f"(({a(i)}-({a(j)}))^2+({b(i)}-({b(j)}))^2)"


def write_pattern(pattern, folder, dest):
    raw = (folder / pattern).read_text().splitlines()
    funcs = [terms(line) for line in raw[:6]]
    scale = lcm(*(c.denominator for f in funcs for _, c in f))
    identifier, exp, k = map(int, raw[6].split()[1:])
    assert identifier == 0 and exp == k == 1
    keep = list(map(int, raw[7].split()[1].split(",")))
    name = f"TwistedCubicIdeal{pattern}"
    slots = 41 if pattern in ('100','133') else 139
    out = [
        f"import {MOD}", "import TwistedCubicStripSymmetry", "",
        f"namespace {ROOT}.{name}", "", f"open {MOD} TwistedCubicProp3", "open scoped BigOperators",
        "", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
    ]
    signature = f"({VARS} : ℝ)"
    definitions = []
    facts = []
    for i, f in enumerate(funcs):
        blocks = groups(f, slots)
        vector = ",\n".join("  " + term_data(blocks[k], scale) for k in range(slots))
        definitions += [
            f"private def coeff{i} : List Terms := [\n{vector}]",
            f"private def m{i} (k : Fin {slots}) : Terms := coeff{i}[k.val]?.getD []",
        ]
    labels = []
    for i, raw_poly in enumerate(equations(pattern)):
        m, parity = divmod(i, 2)
        c = int(pattern[m])
        a,b = [n for n in range(4) if n not in (m,c)]
        rows = [f"(pts {PTS} {q})" for q in (m,a,b,c)]
        label = "rowL" if parity == 0 else "rowQ"
        source = f"{label} {' '.join(rows)}"
        sql = "1" if parity == 0 else "2"
        hs = (".1",".2.1",".2.2")[m]
        definitions.append(f"private def f{i} : Tagged := {data(terms(raw_poly),slots)}")
        labels.append(f"  have eq{i} : {source}=0 := ((Row_iff ad.1 {m} {c}).mp hh{hs}).{sql}")
        facts.append(f"private theorem f{i}_eval {signature} : taggedEval {AT} f{i}={source} := by\n"
                     f"  simp [f{i},taggedEval,eval,value,pts,{label}] <;> ring")
    fac = [str(Y[i]) for i in range(1,4)]
    fac_eq = [f"{Y[i]}" for i in range(1,4)]
    pair_for = list(itertools.combinations(range(4),2))
    for i,j in pair_for:
        fac.append(singular((X[i]-X[j])**2+(Y[i]-Y[j])**2))
        fac_eq.append(leanfactor(i,j))
    target = TARGETS[pattern][0]
    definitions.append(f"private def tgt : Tagged := {data(terms(target),slots)}")
    facts.append(f"private theorem tgt_eval {signature} : taggedEval {AT} tgt=({target}) := by\n"
                 "  simp [tgt,taggedEval,eval,value] <;> ring")
    factors = []
    for i, chosen in enumerate(keep):
        if not chosen:
            continue
        definitions.append(f"private def h{i} : Tagged := {data(terms(fac[i]),slots)}")
        facts.append(f"private theorem h{i}_eval {signature} : taggedEval {AT} h{i}={fac_eq[i]} := by\n"
                     f"  simp [h{i},taggedEval,eval,value] <;> ring")
        factors.append(i)
    target_data = f"(taggedProduct [(0,[((0,0,0,0,0,0),-{scale})])] tgt)"
    for i in factors:
        target_data = f"(taggedProduct {target_data} h{i})"
    summands = " ++ ".join(f"part m{i} f{i} k" for i in range(6))
    definitions.append(f"private def rhs : Tagged := {target_data}")
    definitions.append(f"private def combined (k : Fin {slots}) : Terms := {summands} ++ slot {slots} k.val rhs")
    extra = " (r : ℚ) (hr : y3=(r:ℝ))" if pattern == "300" else ""
    pat_args = " ".join(pattern)
    negterm = f"[(0,[((0,0,0,0,0,0),-{scale})])]"
    body = [
        *[f"private theorem bucket_{j} : check (combined {j})=true := by decide +kernel"
          for j in range(slots)],
        f"private theorem certificate (i : Fin {slots}) : check (combined i)=true := by",
        "  fin_cases i",
        *[f"  · exact bucket_{j}" for j in range(slots)],
        f"theorem no_admissible {signature} (ad : Adm (pts {PTS})){extra}",
        f"    (hh : Sys (pts {PTS}) {pat_args}) : False := by",
        *labels,
        f"  have negEval : taggedEval {AT} {negterm} = -({scale}:ℝ) := by norm_num [taggedEval,eval,value]",
        f"  have sumZero : (∑ k : Fin {slots}, eval {AT} (combined k)) = 0 :=",
        f"    Finset.sum_eq_zero (fun k _ => check_sound {AT} _ (certificate k))",
        f"  have val := sumZero",
        f"  simp only [combined,eval_append,Finset.sum_add_distrib,part_sum,slot_sum _ (by decide : 0<{slots}),rhs,tagged_eval_product,{','.join(f'f{i}_eval,eq{i}' for i in range(6))},mul_zero,zero_add,tgt_eval,negEval,{','.join(f'h{i}_eval' for i in factors)}] at val",
    ]
    for i in factors:
        if i < 3:
            body.append(f"  have h{i}p : 0<({fac_eq[i]}) := ad.1 {i+1}")
        else:
            a,b = pair_for[i-3]
            body += [
                f"  have h{i}p : 0<({fac_eq[i]}) := by",
                f"    have neq := ad.2.ne (by decide : ({a}:Fin 4)≠{b})",
                "    exact lt_of_le_of_ne (by positivity) (Ne.symm (by",
                "      intro eq",
                f"      have re : {X[a]} = {X[b]} := by nlinarith [sq_nonneg (({Y[a]}:ℝ)-({Y[b]}:ℝ))]",
                f"      have im : {Y[a]} = {Y[b]} := by nlinarith [sq_nonneg (({X[a]}:ℝ)-({X[b]}:ℝ))]",
                f"      exact neq (Complex.ext (by simpa [pts] using re) (by simpa [pts] using im))))",
            ]
    if pattern=="100" or pattern=="133":
        body.append("  have tp : 0<(1:ℝ) := by norm_num")
    elif pattern=="103":
        body.append("  have tp : 0<(x3^2+3*y3^2-2*y3+3) := by nlinarith [sq_nonneg x3,sq_nonneg (3*y3-1)]")
    elif pattern=="123":
        body += ["  have yp : 0<y2 := ad.1 2", "  have tp : 0<y2+1 := by linarith"]
    else:
        body += [
            "  have tn : (3*y3^2+4*y3-3)≠0 := by",
            "    rw [hr]",
            "    intro h",
            "    exact (TwistedCubicStripSymmetry.rational_ordinate_obstruction r).2.2 (by exact_mod_cast h)",
        ]
    if pattern!="300":
        body.append("  have tn := (ne_of_gt tp)")
    body.append(f"  exact (by positivity : 0<({scale}:ℝ)).ne' (by")
    body.append("    " + " ".join(f"have v{i} := (mul_eq_zero.mp {v}).resolve_right h{i}p.ne';"
                                         for i,v in zip(reversed(factors),["val", *[f"v{j}" for j in reversed(factors[1:])]])))
    body.append(f"    have nz := (mul_eq_zero.mp v{factors[0]}).resolve_right tn")
    body.append("    linarith)")
    out.extend(definitions + [""] + facts + [""] + body + ["", "#print axioms no_admissible", "", f"end {ROOT}.{name}"])
    (dest / f"{name}.lean").write_text("\n".join(out)+"\n")
    print(f"{pattern}: {sum(map(len,funcs))} monomials, denominator {scale}", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certs", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("patterns", choices=PATS, nargs="+")
    ns = parser.parse_args()
    for pat in ns.patterns:
        write_pattern(pat, ns.certs, ns.destination)


if __name__ == "__main__":
    main()
