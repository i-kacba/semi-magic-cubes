#!/usr/bin/env python3
"""Lean certificates for WitnessFixedSum.lean §8: the exclusion of one crossing by factorization.

For a crossing u^3 + v^3 = w^3 + z^3 in the Lean orientation of `IsCubeSquare c u v w f g z h k` (w the
smallest root, so u, v > w) this prints the Lean text of

  * the factorizations F1, F2 of n1 = u^3 - w^3 and n2 = v^3 - w^3 (from (x - w)(x^2 + xw + w^2), PARI);
  * a Lucas-Pratt chain proving every odd prime of F1, F2 prime (factors of q - 1 first, PARI znprimroot);
  * the lists L1, L2 of all positive solutions of g^3 = h^3 + n1 and f^3 = k^3 + n2;
  * the floor roots hcs of 3h^2 + 3ah + a^2 = n / a for the divisors a <= A = floor(n^(1/3)), in the order
    of the Lean `divs F`;
  * the case analysis over L1 x L2: a repeated root (decide), a non-positive corner (omega), or a
    corner f^3 + g^3 - z^3 that is a non-cube residue modulo a prime p (cube_mod_ne).
A completion with a positive cube corner and nine distinct roots aborts the script (ALERT).

Run: /tmp/wss-venv/bin/python -B witness_fixed_sum_cert.py TAG u v w z OUT.lean
     /tmp/wss-venv/bin/python -B witness_fixed_sum_cert.py --example '{"name": .., "square_roots": .., "doc": ..}' OUT.lean
This only writes certificates; the kernel checks them.
"""

import math
import sys

import cypari2

from witness_fixed_sum import diff_reps, factor_diff, icbrt, is_cube

pari = cypari2.Pari()


def lean_divs(F):
    """The Lean `divs F`, in the same order."""
    if not F:
        return [1]
    (p, e), rest = F[0], F[1:]
    tail = lean_divs(rest)
    return [p ** j * z for j in range(e + 1) for z in tail]


def phi(a, h):
    return 3 * h * h + 3 * a * h + a * a


def floor_root(n, a):
    """Largest h >= 0 with phi(a, h) <= n / a (needs a^3 <= n)."""
    m = n // a
    h = max(0, (math.isqrt(12 * m - 3 * a * a) - 3 * a) // 6)
    while phi(a, h + 1) <= m:
        h += 1
    while h > 0 and phi(a, h) > m:
        h -= 1
    assert phi(a, h) <= m < phi(a, h + 1)
    return h


def floor_roots(n, A, F):
    out = []
    for a in lean_divs(F):
        assert n % a == 0
        out.append(floor_root(n, a) if a <= A else 0)
    return out


def factor_dict(n):
    fa = pari.factor(n)
    return {int(fa[i, 0]): int(fa[i, 1]) for i in range(int(pari.matsize(fa)[0]))}


def pratt_chain(primes):
    """Lucas-Pratt certificates (q, a, factorization of q - 1), every factor before the prime using it."""
    chain, known = [], {2}

    def cert(q):
        if q in known:
            return
        F = sorted(factor_dict(q - 1).items())
        for p, _ in F:
            cert(p)
        a = int(pari.lift(pari.znprimroot(q)))
        assert q < 2 ** 64 and pow(a, q - 1, q) == 1 and all(pow(a, (q - 1) // p, q) != 1 for p, _ in F)
        chain.append((q, a, F))
        known.add(q)
    for q in sorted(primes):
        cert(q)
    return chain


def noncube_witness(N):
    """Least prime p and r = N mod p such that no cube is r modulo p."""
    p = 2
    while True:
        p = int(pari.nextprime(p + 1))
        r = N % p
        if all(pow(x, 3, p) != r for x in range(p)):
            return p, r


def pairs(lst):
    return "[" + ", ".join(f"({a}, {b})" for a, b in lst) + "]"


def lean_list(xs, piece=256):
    """A Lean list literal; a long list as `List.flatten [[..], [..], ..]`, each piece at most `piece` long
    (a single literal of several thousand entries exceeds the elaborator's recursion depth)."""
    if len(xs) <= piece:
        return "[" + ", ".join(str(x) for x in xs) + "]"
    parts = [xs[i:i + piece] for i in range(0, len(xs), piece)]
    return "List.flatten\n    [" + ",\n     ".join("[" + ", ".join(str(x) for x in part) + "]" for part in parts) + "]"


def chain_text(chain):
    return "[" + ",\n    ".join(f"({q}, {a}, {pairs(F)})" for q, a, F in chain) + "]"


def certificate(tag, u, v, w, z):
    assert u ** 3 + v ** 3 == w ** 3 + z ** 3 and w < u and w < v and len({u, v, w, z}) == 4
    n1, n2 = u ** 3 - w ** 3, v ** 3 - w ** 3
    F1, F2 = sorted(factor_diff(u, w).items()), sorted(factor_diff(v, w).items())
    A1, A2 = icbrt(n1), icbrt(n2)
    L1, L2 = diff_reps(n1, dict(F1)), diff_reps(n2, dict(F2))
    assert (u, w) in L1 and (v, w) in L2
    chain = pratt_chain({p for p, _ in F1 + F2 if p != 2})
    cases, cuts = [], {}
    for g, h in L1:
        for f, k in L2:
            roots = [u, v, w, f, g, z, h, k]
            N = f ** 3 + g ** 3 - z ** 3
            if len(set(roots)) < 8:
                cases.append("repeat")
            elif N <= 0:
                cases.append("nonpositive")
            else:
                if is_cube(N) and icbrt(N) not in roots:
                    sys.exit(f"ALERT: nine distinct positive cubes {[[icbrt(N), u, v], [w, f, g], [z, h, k]]}")
                assert not is_cube(N)
                cuts[N] = noncube_witness(N)
                cases.append(("eight_cube", N, cuts[N], [[None, u, v], [w, f, g], [z, h, k]]))
    t = tag
    out = [f"/-- Crossing `{u}³ + {v}³ = {w}³ + {z}³`: `{u}³ − {w}³ = {n1}` and `{v}³ − {w}³ = {n2}`. -/",
           f"def F{t}a : List (ℕ × ℕ) := {pairs(F1)}",
           f"def F{t}b : List (ℕ × ℕ) := {pairs(F2)}",
           f"def L{t}a : List (ℕ × ℕ) := {pairs(L1)}",
           f"def L{t}b : List (ℕ × ℕ) := {pairs(L2)}",
           f"noncomputable def hcs{t}a : List ℕ := {lean_list(floor_roots(n1, A1, F1))}",
           f"noncomputable def hcs{t}b : List ℕ := {lean_list(floor_roots(n2, A2, F2))}",
           f"def chain{t} : List (ℕ × ℕ × List (ℕ × ℕ)) :=\n  {chain_text(chain)}",
           "",
           f"theorem chain{t}_ok : prattChain [2] chain{t} = true := by decide +kernel",
           f"theorem F{t}a_ok : prodPow F{t}a = {u} ^ 3 - {w} ^ 3 ∧",
           f"    F{t}a.all (fun x => x.1 == 2 || chain{t}.any (fun c => c.1 == x.1)) = true := by decide +kernel",
           f"theorem F{t}b_ok : prodPow F{t}b = {v} ^ 3 - {w} ^ 3 ∧",
           f"    F{t}b.all (fun x => x.1 == 2 || chain{t}.any (fun c => c.1 == x.1)) = true := by decide +kernel",
           f"theorem check{t}a : checkList ({u} ^ 3 - {w} ^ 3) {A1} L{t}a (divs F{t}a) hcs{t}a = true := by decide +kernel",
           f"theorem check{t}b : checkList ({v} ^ 3 - {w} ^ 3) {A2} L{t}b (divs F{t}b) hcs{t}b = true := by decide +kernel",
           ""]
    n_rep = sum(1 for c in cases if c == "repeat")
    n_np = sum(1 for c in cases if c == "nonpositive")
    eight = [c for c in cases if isinstance(c, tuple)]
    summary = (f"{len(L1)} × {len(L2)} integral completions: {n_rep} repeat a cell"
               + (f", {n_np} have a non-positive corner" if n_np else "")
               + (", and " + ", ".join(f"`{N} ≡ {r} (mod {p})`" for N, (p, r) in cuts.items())
                  + " are the non-cube corners of the eight-cube completions" if cuts else ""))
    out += ["set_option linter.unnecessarySeqFocus false in",
            "set_option linter.unusedTactic false in",
            f"/-- **No square has the crossing `{u}³ + {v}³ = {w}³ + {z}³` at a cell** (all sizes, the corner",
            f"unbounded): {summary}. -/",
            f"theorem no_square_{t} (c f g h k : ℕ) : ¬ IsCubeSquare c {u} {v} {w} f g {z} h k := by",
            "  intro hs",
            "  obtain ⟨hg3, hf3, hc3⟩ := square_relations hs (by norm_num) (by norm_num)",
            "  have hpos := hs.2.1",
            "  have hh : 0 < h := hpos h (by simp)",
            "  have hk : 0 < k := hpos k (by simp)",
            "  have hc0 : 0 < c ^ 3 := pow_pos (hpos c (by simp)) 3",
            "  have hgh : h < g := by",
            "    by_contra hcon",
            "    have : g ^ 3 ≤ h ^ 3 := Nat.pow_le_pow_left (by omega) 3",
            "    norm_num at hg3",
            "    omega",
            "  have hfk : k < f := by",
            "    by_contra hcon",
            "    have : f ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3",
            "    norm_num at hf3",
            "    omega",
            f"  have m1 := diff_mem_fact (by norm_num) (chain_primes chain{t}_ok F{t}a_ok.2) F{t}a_ok.1 check{t}a hh hgh hg3",
            f"  have m2 := diff_mem_fact (by norm_num) (chain_primes chain{t}_ok F{t}b_ok.2) F{t}b_ok.1 check{t}b hk hfk hf3",
            "  have hnd := hs.1",
            f"  simp only [L{t}a, L{t}b, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m1 m2",
            "  rcases m1 with " + " | ".join(["⟨rfl, rfl⟩"] * len(L1)) + " <;>",
            "    rcases m2 with " + " | ".join(["⟨rfl, rfl⟩"] * len(L2)) + " <;>"]
    if not n_np and not cuts:
        out += ["    exact absurd (List.Nodup.of_cons hnd) (by decide)"]
    else:
        out += ["    first", "    | exact absurd (List.Nodup.of_cons hnd) (by decide)"]
    if n_np:
        out += ["    | (norm_num at hc3 <;> omega)"]
    for N, (p, r) in cuts.items():
        out += [f"    | (have hc : c ^ 3 = {N} := by norm_num at hc3 <;> omega",
                f"       exact cube_mod_ne (p := {p}) (r := {r}) (by norm_num) (by decide +kernel) c (by rw [hc]))"]
    out += ["",
            f"/-- **No official square has the crossing `{u}³ + {v}³ = {w}³ + {z}³` at any cell.** -/",
            f"theorem official_no_{t} {{m : Fin 3 → Fin 3 → ℕ}} {{t : ℕ}} (hinj : m.Injective2)",
            "    (hcube : ∀ i j, ∃ n : ℕ, 0 < n ∧ m i j = n ^ 3) (hrow : ∀ i, ∑ j, m i j = t)",
            "    (hcol : ∀ j, ∑ i, m i j = t) :",
            "    ¬ ∃ (r : Fin 3 → Fin 3 → ℕ) (i j : Fin 3), (∀ a b, m a b = r a b ^ 3) ∧",
            f"      ((({{r i (o1 j), r i (o2 j)}} : Finset ℕ) = {{{u}, {v}}} ∧",
            f"          ({{r (o1 i) j, r (o2 i) j}} : Finset ℕ) = {{{w}, {z}}}) ∨",
            f"        (({{r i (o1 j), r i (o2 j)}} : Finset ℕ) = {{{w}, {z}}} ∧",
            f"          ({{r (o1 i) j, r (o2 i) j}} : Finset ℕ) = {{{u}, {v}}})) := by",
            "  rintro ⟨r', i, j, hr', hpair⟩",
            "  obtain ⟨r, hr, hcells⟩ := official_cells hinj hcube hrow hcol",
            "  have hrr : r = r' := by",
            "    funext a b",
            "    exact Nat.pow_left_injective (by norm_num : 3 ≠ 0) ((hr a b).symm.trans (hr' a b))",
            "  subst hrr",
            "  obtain ⟨f', g', h', k', hs⟩ := to_placement (hcells i j) hpair",
            f"  exact no_square_{t} _ _ _ _ _ hs"]
    info = {"tag": tag, "crossing": [u, v, w, z], "n1": n1, "n2": n2, "F1": F1, "F2": F2, "A1": A1, "A2": A2,
            "divisors": [len(lean_divs(F1)), len(lean_divs(F2))], "L1": L1, "L2": L2, "chain_length": len(chain),
            "largest_prime": max(p for p, _ in F1 + F2), "completions": len(cases), "repeat": n_rep,
            "nonpositive": n_np, "eight_cube": [[c[1], c[2], c[3]] for c in eight]}
    return "\n".join(out) + "\n", info


def example_text(name, square_roots, doc, record=False):
    """Lean theorem for an eight-cube square [[None, a, b], [d, e, f], [g, h, i]]: equal line sums, eight
    distinct positive roots and a non-cube corner (cube_mod_ne at the least prime where the corner is not a
    cube residue).  With record=True also: the corner is a cube residue modulo every prime below that prime
    (the form of c2_residues)."""
    (_, a, b), (d, e, f), (g, h, i) = square_roots
    S = d ** 3 + e ** 3 + f ** 3
    C = S - a ** 3 - b ** 3
    assert C > 0 and not is_cube(C) and len({a, b, d, e, f, g, h, i}) == 8
    assert all(sum(x ** 3 for x in line) == S for line in ((g, h, i), (a, e, h), (b, f, i))) and C + d ** 3 + g ** 3 == S
    p, r = noncube_witness(C)
    lines = [f"/-- {doc} -/",
             f"theorem {name} :",
             f"    let C : ℕ := {C}",
             f"    let S : ℕ := {S}",
             f"    C + {a} ^ 3 + {b} ^ 3 = S ∧ {d} ^ 3 + {e} ^ 3 + {f} ^ 3 = S ∧ {g} ^ 3 + {h} ^ 3 + {i} ^ 3 = S ∧",
             f"      C + {d} ^ 3 + {g} ^ 3 = S ∧ {a} ^ 3 + {e} ^ 3 + {h} ^ 3 = S ∧ {b} ^ 3 + {f} ^ 3 + {i} ^ 3 = S ∧",
             f"      ([{a}, {b}, {d}, {e}, {f}, {g}, {h}, {i}] : List ℕ).Nodup ∧ ∀ c : ℕ, c ^ 3 ≠ C := by",
             "  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide,",
             f"    fun c hc => cube_mod_ne (p := {p}) (r := {r}) (by norm_num) (by decide +kernel) c ?_⟩",
             "  rw [hc]"]
    if record:
        lines += ["",
                  f"/-- The corner of `{name}` is a cube residue modulo every prime below {p}, and not modulo {p}. -/",
                  f"theorem {name}_residues :",
                  f"    (∀ p < {p}, Nat.Prime p → ∃ x < p, x ^ 3 % p = {C} % p) ∧ Nat.Prime {p} ∧",
                  f"      ∀ x < {p}, x ^ 3 % {p} ≠ {C} % {p} := by",
                  "  refine ⟨by decide +kernel, by norm_num, by decide +kernel⟩"]
    return "\n".join(lines) + "\n", p, r


def forms_text(forms_path, name, chunk):
    """Lean lists of `Ex9` records (a, b, d, e, f, g, h, i, p) for the eight-cube squares of a forms file
    (summarize_band --forms-out), p the least prime at which the corner is not a cube residue, in chunks
    checked by `eightOK_all`."""
    import json
    recs = []
    with open(forms_path) as fh:
        for line in fh:
            f = json.loads(line)
            (_, a, b), (d, e, ff), (g, h, i) = f["square_roots"]
            C = d ** 3 + e ** 3 + ff ** 3 - a ** 3 - b ** 3
            assert C == int(f["corner"]) and C > 0 and not is_cube(C)
            recs.append((a, b, d, e, ff, g, h, i, noncube_witness(C)[0]))
    out, names = [], []
    for k in range(0, len(recs), chunk):
        nm = f"{name}_{k // chunk}"
        names.append(nm)
        body = ",\n    ".join("(" + ", ".join(map(str, r)) + ")" for r in recs[k:k + chunk])
        out += ["set_option maxRecDepth 16384 in", f"def {nm} : List Ex9 :=\n  [{body}]",
                f"theorem {nm}_ok : {nm}.all eightOK = true := by decide +kernel",
                f"/-- Records {k + 1}–{min(k + chunk, len(recs))} of `{forms_path}`: eight-cube squares. -/",
                f"theorem {nm}_squares : ∀ a b d e f g h i p, (a, b, d, e, f, g, h, i, p) ∈ {nm} →",
                "    EightCubeSquare (d ^ 3 + e ^ 3 + f ^ 3 - a ^ 3 - b ^ 3) a b d e f g h i :=",
                f"  eightOK_all {nm}_ok", ""]
    return "\n".join(out), names, len(recs), max((r[-1] for r in recs), default=0)


if __name__ == "__main__":
    if sys.argv[1] == "--forms":
        text, names, n, pmax = forms_text(sys.argv[2], sys.argv[4], int(sys.argv[5]) if len(sys.argv) > 5 else 500)
        with open(sys.argv[3], "w") as fh:
            fh.write(text)
        print({"records": n, "chunks": names, "largest_residue_prime": pmax}, file=sys.stderr)
        sys.exit(0)
    if sys.argv[1] == "--example":
        import json
        spec = json.loads(sys.argv[2])
        text, p, r = example_text(spec["name"], spec["square_roots"], spec["doc"], spec.get("record", False))
        with open(sys.argv[3], "w") as fh:
            fh.write(text)
        print({"noncube_prime": p, "residue": r}, file=sys.stderr)
        sys.exit(0)
    tag = sys.argv[1]
    u, v, w, z = map(int, sys.argv[2:6])
    text, info = certificate(tag, u, v, w, z)
    with open(sys.argv[6], "w") as fh:
        fh.write(text)
    print(info, file=sys.stderr)
