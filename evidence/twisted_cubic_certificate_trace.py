"""Emit an exact ideal identity as small Lean polynomial reduction steps."""

import argparse
from pathlib import Path
from unittest.mock import patch

import sympy as sp
from sympy.polys import groebnertools
from sympy.polys.rings import PolyElement, ring

from twisted_cubic_certificate_probe import PATS, TARGETS, equations, X, Y
from twisted_cubic_certificate_lean import VARS, PTS, leanfactor

FACTORS = {
    "100": [(1, 2), (1, 3)],
    "103": [(0, 2), (0, 3), (1, 2), (1, 3)],
    "123": [(0, 3), (1, 2), (1, 3)],
    "133": [(1, 2), (1, 3)],
    "300": [(1, 2), (1, 3), (2, 3)],
}


def proof_steps(F, target, R):
    nodes = {}
    milestones = set(F)
    original_spoly = groebnertools.spoly

    def remember(p, dependencies):
        if p and p not in nodes:
            nodes[p] = dependencies
        return p

    for p in F:
        remember(p, [])

    def rem(p, divisors):
        quotients, out = p.div(divisors)
        return remember(out, [(R.one, p), *[(-q, d) for q, d in zip(quotients, divisors) if q]])

    def monic(p):
        out = remember(p.quo_ground(p.LC), [(R.ground_new(1 / p.LC), p)])
        milestones.add(out)
        return out

    def spoly(f, g, R):
        lcm = R.monomial_lcm(f.LM, g.LM)
        left = R.term_new(R.monomial_div(lcm, f.LM), 1)
        right = R.term_new(R.monomial_div(lcm, g.LM), -1)
        return remember(original_spoly(f, g, R), [(left, f), (right, g)])

    with patch.object(PolyElement, "rem", rem), patch.object(PolyElement, "monic", monic), \
            patch.object(groebnertools, "spoly", spoly):
        basis = groebnertools._buchberger(F, R)

    quotients, out = target.div(basis)
    assert not out
    remember(target, [(q, d) for q, d in zip(quotients, basis) if q])
    milestones.add(target)
    needed = set()
    compact = {}

    def expand(p, scalar, coeffs):
        if p in milestones:
            coeffs[p] = coeffs.get(p, R.zero) + scalar
            return
        for q, d in nodes[p]:
            expand(d, scalar * q, coeffs)

    def visit(p):
        if p in needed:
            return
        needed.add(p)
        coeffs = {}
        for q, d in nodes[p]:
            expand(d, q, coeffs)
        compact[p] = [(q, d) for d, q in coeffs.items() if q]
        for _, d in compact[p]:
            visit(d)

    visit(target)
    steps = [(p, compact[p]) for p in nodes if p in needed and compact[p]]
    used_basis = [p for p, q in zip(basis, quotients) if q]
    return steps, used_basis


def lean(poly):
    return str(poly).replace("**", "^")


def emit(pat, dest, chunk_size, reduce_factors):
    name = f"TwistedCubicIdeal{pat}"
    R, *_ = ring(VARS.replace(" ", ","), sp.QQ, "grevlex")
    F = [R.from_expr(sp.sympify(s)) for s in equations(pat)]
    product = "*".join(leanfactor(i, j) for i, j in FACTORS[pat])
    target = TARGETS[pat][0]
    value = f"({target})*{product}"
    value_poly = R.from_expr(sp.sympify(value))
    steps, basis = proof_steps(F, value_poly, R)
    if reduce_factors:
        assert steps[-1][0] == value_poly
        steps = steps[:-1]
    labels = {p: f"f{i}" for i, p in enumerate(F)}
    equations_ = "\n    ".join(f"(f{i} : {lean(p)} = 0)" for i, p in enumerate(F))
    extra = " (r : ℚ) (hr : y3 = (r : ℝ))" if pat == "300" else ""
    pat_args = " ".join(pat)
    consequence = "ordinate_constraint" if pat == "300" else "no_admissible"
    goal = f"{target} = 0" if pat == "300" else "False"
    body = [
        f"theorem {consequence} ({VARS} : ℝ) (ad : Adm (pts {PTS}))",
        f"    (hh : Sys (pts {PTS}) {pat_args}) : {goal} := by",
    ]
    for i, p in enumerate(F):
        m, parity = divmod(i, 2)
        c = int(pat[m])
        a, b = [n for n in range(4) if n not in (m, c)]
        args = " ".join(f"(pts {PTS} {n})" for n in (m, a, b, c))
        row = "rowL" if parity == 0 else "rowQ"
        pr = (".1", ".2.1", ".2.2")[m]
        body.extend([f"  have e{i} : {row} {args} = 0 := ((Row_iff ad.1 {m} {c}).mp hh{pr}).{parity+1}",
                     f"  have f{i} : {lean(p)} = 0 := by",
                     f"    simp only [pts, {row}] at e{i}",
                     f"    linear_combination e{i}"])
    body.append(f"  have eq := identity {VARS} " + " ".join(f"f{i}" for i in range(len(F))))
    for n, (i, j) in enumerate(FACTORS[pat]):
        body.extend([
            f"  have d{n} : {leanfactor(i, j)} ≠ 0 := by",
            "    intro dz",
        ])
        for label, coords, other in (("re", X, Y), ("im", Y, X)):
            delta = f"(({coords[i]}:ℝ)-({coords[j]}:ℝ))"
            opposite = f"(({other[i]}:ℝ)-({other[j]}:ℝ))"
            if chunk_size:
                body.extend([f"    have {label} : {coords[i]} = {coords[j]} := by",
                             f"      have h : {delta}^2=0 := by",
                             f"        linarith only [dz, sq_nonneg {delta}, sq_nonneg {opposite}]",
                             "      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp h)"])
            else:
                body.append(f"    have {label} : {coords[i]} = {coords[j]} := by nlinarith [sq_nonneg {opposite}]")
        body.extend([f"    exact ad.2.ne (by decide : ({i}:Fin 4) ≠ {j})",
                     "      (Complex.ext (by simpa [pts] using re) (by simpa [pts] using im))"])
    for n in reversed(range(len(FACTORS[pat]))):
        body.append(f"  have eq := (mul_eq_zero.mp eq).resolve_right d{n}")
    if pat in ("100", "133"):
        body.append("  norm_num at eq")
    elif pat == "103":
        body.append("  nlinarith only [eq, sq_nonneg x3, sq_nonneg (3*y3-1)]" if chunk_size
                    else "  nlinarith [sq_nonneg x3, sq_nonneg (3*y3-1)]")
    elif pat == "123":
        body.extend(["  have p := ad.1 2", "  change 0<y2 at p",
                     "  linarith only [p, eq]" if chunk_size else "  linarith"])
    else:
        body.extend(["  exact eq", "",
                     f"theorem no_admissible ({VARS} : ℝ) (ad : Adm (pts {PTS})){extra}",
                     f"    (hh : Sys (pts {PTS}) {pat_args}) : False := by",
                     f"  have eq := ordinate_constraint {VARS} ad hh",
                     "  rw [hr] at eq",
                     "  exact (TwistedCubicStripSymmetry.rational_ordinate_obstruction r).2.2 (by exact_mod_cast eq)",
                     "", "#print axioms ordinate_constraint"])
    root = f"OMA.SemiMagicCubes.{name}"
    def header(dependency):
        return [f"import {dependency}", "", f"namespace {root}",
                "open TwistedCubicProp3", "", "set_option maxHeartbeats 0",
                "set_option maxRecDepth 8192", ""]

    def save(module, lines):
        path = dest / f"{module}.lean"
        path.write_text("\n".join([*lines, "", f"end {root}", ""]))
        return path.stat().st_size

    dependency = "TwistedCubicStripSymmetry"
    lines = header(dependency)
    prefix = "" if chunk_size else "private "
    calls = []
    assembly = []
    roots = " ".join(f"f{i}" for i in range(len(F)))
    root_premises = " ".join(f"(f{i} : pf{i} {VARS}=0)" for i in range(len(F)))
    bytes_written = 0
    for p, label in labels.items():
        lines.append(f"{prefix}noncomputable def p{label} ({VARS} : ℝ) : ℝ := {lean(p)}")
    for i, (p, deps) in enumerate(steps):
        label = f"h{i}"
        dependencies = [labels[d] for _, d in deps]
        premises = " ".join(f"({d} : p{d} {VARS}=0)" for d in dependencies)
        unfold = ", ".join(f"p{d}" for d in [label, *dependencies])
        comb = " + ".join(f"({lean(q)}) * {d}" for (q, _), d in zip(deps, dependencies))
        polynomial = value if chunk_size and p == value_poly else lean(p)
        lines.extend([f"{prefix}noncomputable def p{label} ({VARS} : ℝ) : ℝ := {polynomial}",
                      f"{prefix}theorem m{label} ({VARS} : ℝ) {premises} : p{label} {VARS}=0 := by",
                      f"  simp only [{unfold}] at *", f"  linear_combination {comb}"])
        calls.append(f"  have {label} := m{label} {VARS} " + " ".join(dependencies))
        arguments = " ".join(f"(zero_{d} {VARS} {roots})" if d.startswith("h") else d
                             for d in dependencies)
        assembly.extend([
            f"private theorem zero_{label} ({VARS} : ℝ) {root_premises} : p{label} {VARS}=0 :=",
            f"  m{label} {VARS} {arguments}",
        ])
        labels[p] = label
        if chunk_size and ((i+1) % chunk_size == 0 or i+1 == len(steps)):
            module = f"{name}Trace{(i+chunk_size)//chunk_size:02}"
            bytes_written += save(module, lines)
            dependency = module
            lines = header(dependency)
    if reduce_factors:
        factors = [leanfactor(i, j) for i, j in reversed(FACTORS[pat])] + [f"({target})"]
        finish = ["  calc", f"    {value} = (1:ℝ)*{'*'.join(factors)} := by",
                  "      simp only [one_mul]", "      ac_rfl"]
        remainder = R.one
        for i, factor in enumerate(factors):
            previous = lean(remainder)
            qs, remainder = (remainder * R.from_expr(sp.sympify(factor))).div(basis)
            used = [(q, labels[p]) for p, q in zip(basis, qs) if q]
            local = " ".join(f"({d} : p{d} {VARS}=0)" for _, d in used)
            result = lean(remainder)
            step = f"factorStep{i}"
            lines += [f"theorem {step} ({VARS} : ℝ) {local} : ({previous})*{factor}=({result}) := by"]
            if used:
                defs = ", ".join(f"p{d}" for _, d in used)
                comb = " + ".join(f"({lean(q)}) * {d}" for q, d in used)
                lines += [f"  simp only [{defs}] at *", f"  linear_combination {comb}"]
            else:
                lines.append("  ring")
            module = f"{name}Factor{i+1:02}"
            bytes_written += save(module, lines)
            lines = header(module)
            applied = " ".join(f"(zero_{d} {VARS} {roots})" if d.startswith("h") else d
                               for _, d in used)
            rhs = "*".join([f"({result})", *factors[i+1:]])
            finish.append(f"    _ = {rhs} := by rw [{step} {VARS} {applied}]")
        assert not remainder
    else:
        last = labels[value_poly]
        finish = [f"  exact zero_{last} {VARS} {roots}"] if chunk_size else [
            f"  unfold p{last} at {last}", f"  linear_combination {last}"
        ]
    if chunk_size:
        lines += assembly
        calls = []
    lines.extend(["", f"private theorem identity ({VARS} : ℝ)", f"    {equations_} :",
                  f"    {value}=0 := by", *calls, *finish, "", *body, "",
                  "#print axioms no_admissible"])
    bytes_written += save(name, lines)
    print(pat, len(steps), bytes_written, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("destination", type=Path)
    parser.add_argument("patterns", choices=PATS, nargs="+")
    parser.add_argument("--chunk-size", type=int, default=0,
                        help="Split the proof into modules so audited prefixes survive a timeout.")
    parser.add_argument("--reduce-factors", action="store_true",
                        help="Reduce the target one factor at a time using the same basis.")
    args = parser.parse_args()
    if args.chunk_size < 0:
        parser.error("--chunk-size must be nonnegative")
    if args.reduce_factors and not args.chunk_size:
        parser.error("--reduce-factors requires --chunk-size")
    args.destination.mkdir(parents=True, exist_ok=True)
    for pattern in args.patterns:
        emit(pattern, args.destination, args.chunk_size, args.reduce_factors)

