# Reduction of `y² = x³ + 784` at good primes

Lean files, pinned to Lean 4.33.1 and formal-conjectures `9097e2f`:

| File | Check log |
|---|---|
| [ExclusiveDiagonalReduction.lean](../lean/ExclusiveDiagonalReduction.lean) | [log](../evidence/exclusive_diagonal_reduction_lean.log) |
| [ExclusiveDiagonalReductionRow.lean](../lean/ExclusiveDiagonalReductionRow.lean) | [log](../evidence/exclusive_diagonal_reduction_row_lean.log) |

Neither file uses `sorry` or `native_decide`, and the axioms are at most `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

- **`redHom`.** The reduction map is a homomorphism for any rational `D` and prime `ℓ` such that:
  - `ℓ ∤ den D`;
  - `2` and `3` are nonzero modulo `ℓ`;
  - `D` is nonzero modulo `ℓ`.

  These are the fields of the structure `Good`. The map is `E_D(ℚ) → E_D(𝔽_ℓ)`. It sends `(x, y)` to `(x mod ℓ, y mod ℓ)` when `ℓ ∤ den x`, and every other point to `0`. It is an `AddMonoidHom`.
- **`reductionHom ℓ`.** This is exactly `ExclusiveDiagonalMW.ReductionHom ℓ` for `y² = x³ + 784`, for every prime `ℓ` with `2, 3, 784` nonzero modulo `ℓ`, that is, every `ℓ ∉ {2, 3, 7}`. The instances `red5`, `red11`, `red13`, `red17`, `red23`, `red43`, `red71` and `red163` cover every `ReductionHom` premise used in this folder.
- **`row_not_781_of_weak2`** (`ExclusiveDiagonalReductionRow`): `Weak2` alone excludes the exclusive decomposition `(7,1,8)` for actual scale-133 rows.
- **`row_not_781_of_finiteIndex`** (`ExclusiveDiagonalReductionRow`): the same, from `FiniteIndex` alone.

## The proof

Mathlib has no reduction map on points. It has the minimal-model and reduction-type file `EllipticCurve/Reduction.lean`, but no Néron model and no projective group reduction. So the proof works directly with Mathlib's affine group law `Affine.Point.add` and handles every case.

`Intg q` means `ℓ ∤ q.den`. The residue is the field cast `ℚ → ZMod ℓ`, compatible with `+`, `−` and `·` on integral elements (`cast_add`, `cast_mul`, `cast_sub`, `cast_pow`) and with division by a residue unit (`intg_div`). Valuation bridges (`val_nonneg`, `intg_of_val`, `zero_of_val`, `val_zero`) connect this to `padicValRat`.

| Case | Lean | Argument |
|---|---|---|
| both `x` integral, residues not opposite | `slope_good`, `sum_good` | The slope is integral and reduces to the `𝔽_ℓ` slope. For equal residues it uses the uniform form `(x₁² + x₁x₂ + x₂²)/(y₁ + y₂)`, which covers both the chord and the tangent. |
| both integral, opposite residues, points not opposite | `sum_opposite` | `1/slope` is integral with residue 0, so the sum has non-integral `x`. |
| both integral and opposite | `red_int_int` | Both sides are `0`. |
| `x₁` non-integral, `x₂` integral | `inf_coords`, `sum_mixed` | Detailed below. |
| both non-integral | `red_inf_inf` | Detailed below. |

**Mixed case** (`x₁` non-integral, `x₂` integral).

- Put `s = x₁/y₁` and `X = 1 − D/y₁²`. Then `s ≡ 0`, `X ≡ 1`, `x₁ = X/s²` and `y₁ = X/s³`.
- With `U = X − x₂s² ≡ 1`, the sum `(x₃, y₃)` satisfies `x₃ − x₂ = s·Kₓ/U²` and `y₃ − y₂ = s·K_y/U³`, with explicit integral polynomials `Kₓ` and `K_y`.
- The `linear_combination` cofactors were found by polynomial division and are checked by the kernel.
- So the sum reduces to `(x₂, y₂)`.

**Both non-integral.** If `P + Q` were integral, the mixed case applied to `(P + Q) + (−Q) = P` would make `P` reduce to an affine point. It reduces to `0`, a contradiction.

## Exact status of the `(7,1,8)` chain

- `ReductionHom` is no longer a premise anywhere.
- `row_not_781_of_weak2` leaves `Weak2` as the only global input.
- `row_not_781_of_finiteIndex` leaves `FiniteIndex` (rank at most one) as the only global input.
- `ExclusiveDiagonalHeightRow.finiteIndex` discharges `FiniteIndex`, and `ExclusiveDiagonalSix.weak2` discharges `Weak2`. [Unconditional row exclusion](../lean/ExclusiveDiagonalHeightRow.lean)
