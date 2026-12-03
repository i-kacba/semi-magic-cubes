# Ratio 3: 3-adic termination of the descent

Lean file: [RatioThreeTripling.lean](../lean/RatioThreeTripling.lean). It imports `RatioThreeExclusion`
and uses Mathlib's group law on `WeierstrassCurve.Affine.Point`. It uses standard axioms only,
with no `sorry` or `native_decide` ([log](../evidence/ratio_three_tripling_lean.log): a clean sequential
build of ResearchClaims → RectangleQuotient → RatioThreeExclusion → RatioThreeTripling, pinned
Lean 4.33.1).

The curve is `E : Y² = X³ + (3X+36)²`, i.e. `[0, 9, 0, 216, 1296]`. This is
`PositivePoint 3 1`; the model is minimal at 3. Below, `‖·‖` is the 3-adic norm on `ℚ` and `v`
the 3-adic valuation.

## Status

- **Proved here:** the termination, unconditionally.
- **Proved in [ratio_three_descent.md](ratio_three_descent.md):** the 3-divisibility (cover)
  statement `Weak3 : E(ℚ) = 3E(ℚ) + E(ℚ)[3]`, as `RatioThreeDescent.weak3`.
- **Together:** `E(ℚ) = {0, (0, ±36)}`, and the ratio-3 grid exclusion holds in both orientations
  (`RatioThreeDescent.grid_ratio_three`). No height, no Mordell–Weil finiteness and no rank
  input are used.

## Termination (proved)

| Lean | Statement |
|---|---|
| `triple_some` | For `P = (x, y)` with `y ≠ 0` and `ψ₃(x) ≠ 0`, the point `3P` is affine and `x(3P)·ψ₃(x)² = φ₃(x)`. Here `ψ₃ = 3x(x+12)(x²+432)` and `φ₃ = x⁹ − 2592x⁷ − … + 139314069504`. It is derived from Mathlib's chord–tangent formulas, not assumed. |
| `big_case` | If `‖x‖ ≥ 1`, then `‖φ₃‖ = ‖x‖⁹` and `‖ψ₃‖ = ‖x‖⁴/3`. |
| `no_valuation_one` | `v(x) = 1` does not occur on `E`, because `‖y‖² = ‖f(x)‖ = 3⁻³` is impossible. |
| `small_case` | If `0 < ‖x‖ < 1`, then `‖x‖ ≤ 1/9`, `‖ψ₃‖ = ‖x‖/243` and `‖φ₃‖ = 3⁻¹²`. |
| `affine_triple` | Bounded multiplication with `M = 3`: for every affine `P` with `x ≠ 0`, `‖x(3P)‖ ≥ 9·max(1, ‖x(P)‖)`. |
| `formal_gain` | On formal points (`‖x‖ ≥ 1`), `‖x(3P)‖ = 9‖x(P)‖` exactly: the formal parameter gains exactly one 3. |
| `three_torsion_iff` | `3P = 0` if and only if `x(P) = 0`, so `E(ℚ)[3] = {0, (0, ±36)}`. |
| `deep_pow`, `den_of_three_pow` | If `R = 3ⁿQ` is affine, then `9ⁿ` divides the denominator of `x(R)`. |
| `divisible_eq_zero` | A rational point divisible by every power of 3 is `0`. |

The bounded tripling, by residue class of `x`:

| Class | Reduction | `x(3P)` |
|---|---|---|
| `v(x) ≤ −2` | formal group `E₁` | `v` drops by exactly 2 |
| `v(x) = 0` | nonsingular `(1, ±1) mod 3` | `v = −2`, so `3P ∈ E₁` |
| `v(x) = 1` | — | impossible |
| `v(x) ≥ 2` | the cusp `(0, 0)` | `v = 2 − 2v(x) ≤ −2`; `x = 0` gives `3P = 0` |

So 3 kills `E(ℚ₃)/E₁` (PARI: Kodaira type IV\*, `c₃ = 3`). The argument does not depend on the
residue of a unit `x`: every non-leading coefficient of `φ₃` is divisible by 81.

## The cover statement

```
Weak3 : ∀ P, ∃ Q t, 3t = 0 ∧ P = 3Q + t
```

`torsion_of_weak3` turns `Weak3` into `E(ℚ) = E(ℚ)[3]`. Iterating `P = 3Q₁ + t`,
`Q₁ = 3Q₂ + t₂`, … makes `P − t` divisible by every `3ⁿ`, and `divisible_eq_zero` finishes.
`weak3_iff` shows that `Weak3` is equivalent to `E(ℚ) = {0, (0, ±36)}`, so a descent only has to
show `P ∈ 3E(ℚ) + E(ℚ)[3]`. It does not have to make anything decrease.

`RatioThreeDescent.weak3` proves it with the two 3-isogeny descents, `T = (0, 36)` and
`φ : E → E' = E/⟨T⟩ ≅ H₁ ≅ D`:

- **(S1)**: `y − 3x − 36 ∈ {1, 3, 9}·ℚ*³` for every rational point, with the local condition
  at 2.
- **(S2)**: points of `H₁` have trivial φ-class, by ℤ[ζ] unique factorization and the local
  condition at 3.
- **The cycle**: `3Q = φ̂(R)`, checked in Mathlib's group law.
