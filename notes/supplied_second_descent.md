# The second supplied table: unconditional exclusion via ratio 19/5

**Result.** `SuppliedSecondDescent.second_not_realizable : ¬ Realizable secondOffsets`. The table
`H = 3, 228, 231`, `V = 60, 70, 130` is not realizable at any positive rational scale and base.

- Lean 4.33.1 (commit `819816b2e0a3`) proves it with no external input. It closes the PARI-only
  rank-zero hypothesis of `SuppliedShapeExclusion.second_excluded` for this table.
- The first table (`first_excluded`) still rests on PARI.
- Kernel log: [supplied_second_descent_lean.log](../evidence/supplied_second_descent_lean.log), the whole
  import chain from fresh oleans with `#print axioms`.
- Every listed result depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no
  `sorry`, no `native_decide` and no new axiom.

## Choice of ratio

`second_excluded` needs no marked point at one of `19/5`, `3/70`, `114/65`. Each quotient
`E(n,m): Y² = X³ + (3nX + 4nm²)²` has rank 0 and torsion `ℤ/3` (PARI).

| `m/n` | `2b` | `κ = 8n(m² − n²)` | `Sel^α` | `Sel^α̂` | every point of `H` has `3 ∣ w` |
|---|---|---|---|---|---|
| **19/5** | `2³·5·19²` | `2⁷·3·5·7` | `⟨2b⟩` | `0` | yes |
| 3/70 | `2⁴·3²·5·7` | `−2⁴·5·7·67·73` | `⟨2b⟩` | `0` | no |
| 114/65 | `2⁵·3²·5·13·19²` | `2³·5·7²·13·179` | 27 elements | `0` | no |

Only 19/5 has tight Selmer groups together with the 3-adic structure that lets the
`RectangleQuotientRankTermination` argument close the descent. It is also the smallest.

## The curve

`E₂ = E(5, 19): Y² = X³ + (15X + 7220)²` (`a = 15`, `b = 7220`, `2b = 14440`) is
`PositivePoint 19 5`. It comes from the rectangle `3, 63, 231, 291` with `k = 12`. Its Hesse model
is

```text
H₂: t³ − v³ − 30tvw = 14440 w³,  origin (1 : 1 : 0),
```

with `L₁ = (v − 10w) + (t + v)ζ`, `L₀ = t − v − 10w` and `L₀·N(L₁) = 13440 w³ + H₂`.

## Lean modules

| Module (imports) | Results |
|---|---|
| [SuppliedSecondDescentAlpha](../lean/SuppliedSecondDescentAlpha.lean) (`RectangleQuotientRank`) | `int_class`: `u = y + z(15x + 7220z²)` is `1`, `2b` or `(2b)²` modulo cubes. The local conditions are `local_two` (2-adic) and `local_nodal` at 7, which divides `m² − n²` once. `alpha_class` is the rational form. |
| [SuppliedSecondDescentDual](../lean/SuppliedSecondDescentDual.lean) (`RectangleQuotientRankDual`) | `dual_local_nodal` at 19, with `z = 7` and `κ ≡ 7 = 4³`. `dual_local_five` at the inert prime `5 = n`. `classify_dual` decides the 30 candidates `ζ^k ρ (√−3)^j`, `ρ ∈ {1, π, π², π̄, π̄²}`, `π = 3 + 2ζ`. `dualDescent_of_dualClass`. |
| [SuppliedSecondDescentFactorization](../lean/SuppliedSecondDescentFactorization.lean) (`SuppliedSecondDescentDual`, `RectangleQuotientRankFactorization`) | `common_prime_dvd`, `cube_part`, `dualClass`, `dualDescent`. Here `κ = −η²·2⁷·5·λ²·π π̄`, five prime factors. |
| [SuppliedSecondDescent](../lean/SuppliedSecondDescent.lean) (`SuppliedSecondDescentAlpha`, `SuppliedSecondDescentFactorization`, `RectangleQuotientRankTermination`) | `E_point`, `three_dvd`, `trip_val`, `descent_step`, **`hesseOnlyPoint`**, `x_eq_zero`, `not_positivePoint`, `no_mark`, **`second_not_realizable`**. |

## What is reused and what is new

The modules follow the 64477/67 proof
([rectangle_quotient_rank.md](rectangle_quotient_rank.md)). They import its generic parts:
- valuation and cube-character lemmas;
- the pair algebra of `ℤ[ζ]`;
- the Eisenstein UFD lemmas (Mathlib class number one and units);
- `split_pow`, `lam_pow`, `unit_form`;
- the tripling-map algebra and the 3-adic valuation lemmas.

Curve-specific parts:

- **α side, 2-adic.** The round-1 argument carries over with `b/4 = 1805`. The case `x = 2·odd`
  is impossible mod 16. The other cases give `v₂(u) ∈ {0, 3}` or `v₂(u') = 3`.
- **α side, 7.** The reduction is `Y² = (X + n²)(X + 4n²)²`, so `U ≡ (s + 5)³` away from the node.
  At the node, lifting to `p²` uses `F₀ = (b − 20n³)(b − 4n³) = 4720·6720`, divisible by 7
  exactly once.
- **α classification.** `χ₇(2) = χ₇(5) = χ₇(19)`, so with `e₂ = 0` the 27 classes reduce to
  `{1, 5·19², 5²·19}`.
- **α̂ side, 5.** `H₂ ≡ t³ − v³ (mod 5)`, so `t ≡ v`. If `5 ∣ v`, then `5³ ∣ L₀·N(L₁) = κw³`
  while `5 ∥ κ` and `5 ∤ w`, a contradiction. So `L₁ ≡ v(1 + 2ζ)` is a unit of `𝔽₂₅`, and
  `L₁⁸ = 1` forces `e⁸ = 1`. This is a finite check on pairs mod 5.
- **Termination.** Mod 9, every integer point of `H₂` has `3 ∣ w`. For a primitive point,
  `Φ = φ ∘ φ̂` gives `v₃(N(F + Gζ)) = 1`, `v₃(v(ΦP)) = 1` and `v₃(w(ΦP)) = v₃(w) + 2`. The link
  `Φ(P'') = κ·P'` or `κ·ι(P')` comes from the two descents exactly as for 64477/67. Infinite
  descent on `v₃(w)` gives `hesseOnlyPoint`.

## Boundary

- **Formal.** Everything, from the curve equation to `second_not_realizable`.
- **Cross-checks only.** PARI rank 0 and torsion `ℤ/3`. The local Selmer data above come from
  `selmer(5, 19)` in [rectangle_quotient_rank.py](../evidence/rectangle_quotient_rank.py), and the
  brute-force residue checks done before formalizing.
- **Not covered.** The first supplied table and the other two ratios of the second table.
