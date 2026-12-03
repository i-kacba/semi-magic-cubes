# Exactness and translation by `±P₂` for the dual descent on `y² = x³ + 16·3926²`

Lean 4.33.1 and formal-conjectures `9097e2f`.

| File | sha256 | Status |
|---|---|---|
| [ExclusiveDiagonal3926Exact.lean](../lean/ExclusiveDiagonal3926Exact.lean) | `af1359b2…` | checked, [log](../evidence/exclusive_diagonal_3926_exact_lean.log), 16 s |
| [ExclusiveDiagonal3926Translation.lean](../lean/ExclusiveDiagonal3926Translation.lean) | `6cafe9e4…` | checked, [log](../evidence/exclusive_diagonal_3926_translation_lean.log), 37 s |
| [ExclusiveDiagonal3926TranslationWeak.lean](../lean/ExclusiveDiagonal3926TranslationWeak.lean) | `19219e0e…` | checked in the original environment, [log](../evidence/exclusive_diagonal_3926_translation_weak_lean.log), 10 s |
| [ExclusiveDiagonal3926TranslationFive.lean](../lean/ExclusiveDiagonal3926TranslationFive.lean) | `6bef32c2…` | checked in the original environment, [log](../evidence/exclusive_diagonal_3926_translation_five_lean.log), 126 s |

- No file uses `sorry` or `native_decide`.
- The axioms are at most `propext`, `Classical.choice` and `Quot.sound`, also for every module in
  the closure.
- The translation log has two unused-simp-argument lint warnings and no errors.
- `Exact` and `Translation` ran on local machine under a 4 GiB cap; no cgroup peak was recorded.
- `TranslationWeak` and `TranslationFive` ran in the original environment in the shared slot (Lean 4.33.1, arm64).
  There the whole import closure was built: 81 modules, including the dual worker's
  `ExclusiveDiagonal3926Dual*`. Every one of those sources is byte-identical to this folder.

## Proved (checked)

The cover is `H : t³ − v³ = 31408w³` with `φ̂(t : v : w) = (tv/w², (t³ + v³)/(2w³))`. That is
`ExclusiveDiagonal3926DescentCover.lift_H`, with `(a, b) = (t, v)`. The dual element is
`(t − ηv)/(t − v)`.

- **`exact_class0`.** If `(t − ηv)δ³ = (t − v)·η²·3926²·γ³` with `δ ≠ 0`, then `P ∈ 3E₃(ℚ)`.
  - The preimage is explicit. Put `g = −7852·λγ/δ` with `λ = η − 1`. Then
    `Q = (g₁² − g₁g₂, g₁³ − g₁²g₂ − 15704)` and `g₁g₂(g₁ − g₂) = 31408`.
  - The tripling is `ExclusiveDiagonal3926Height.triple_some3` (`Gx3 = ψ₃²`).
  - The cofactor identity was found by exact division. The same code at `c = 28` reproduces the
    published 784 cofactor.
- **`transl_P2`.** If `x ≠ 7420/9` and the class is `12(−35 + 53η)`, then `P − P₂ ∈ 3E₃(ℚ)`.
  - `P₂` lifts to `S′ = (−70 : −106 : 3)`, and `R = P′ − S′` is quadratic (`tR`, `vR`, `wR`).
  - `H_R`: `F(R) = q·F`. `E_R`: `x(φ̂(R))` matches Mathlib's `x(P − P₂)`.
  - `K_R`: `277442568·f(R)·ℓ_A³ = (35 + 88η)·f(P′)·ℓ_B³`, with
    `ℓ_A = −3t + 3ηv + (106η − 70)w` and `ℓ_B = (−210η − 528)(t − v) + 23556ηw`. The constant
    comes from the divisor `3(T′ + S′) − 3S′ − 3T′ + 3O′`.
  - `(35 + 88η)·12(−35 + 53η) = 277442568·η²·3926²/3926³`. So the class becomes `η²·3926²`, and
    `exact_class0` applies to `R`.
  - Nondegeneracy:
    - If `R = 0`, then `L = Q = 0` and `(3v − 70w)² = 0`, which gives `x = 7420/9`.
    - If `ℓ_A(P′) = 0`, then `P′ = S′`.
- **`transl_mP2`.** If `x ≠ 7420/9` and the class is `12(53 − 35η) = η·conj(c₁)`, then
  `P + P₂ ∈ 3E₃(ℚ)`. The proof conjugates to `−P` with cover point `(−v : −t : w)`.
- **`x_P2`, `P2m_eq`.** `x = 7420/9` forces `P = ±P₂`.

## Assembly (checked)

`ExclusiveDiagonal3926TranslationWeak` uses the dual worker's
`ExclusiveDiagonal3926DualClass.descent_interface`, whose dual-class representatives are
`c₀ = η²·3926²`, `c₁ = 4η²·π̄₁₃π₁₅₁` and `c₂ = 4η²·π₁₃π̄₁₅₁`.

- `conv1` and `conv2` change representatives by explicit cubes:
  - `216·c₁ = 12(−35 + 53η)·(−2 + 2η)³`;
  - `216·c₂·(1 + η)³ = 12(53 − 35η)·(−2 + 2η)³`.
- The case `x = 7420/9` is handled directly as `Q = ±P₂`.
- **`weak3 : Weak3_3926`**, with no hypothesis.
- **`finiteIndex3926 : FiniteIndex3926`**, by `ExclusiveDiagonal3926Height.finiteIndex_of_weak3`.
- **`row_not_1_151_26`**: no scale-133 row (`H = 152551`, `K = 8727992`) has exclusive
  decomposition `(1,151,26)`, with no hypothesis.
- **`ExclusiveDiagonal3926TranslationFive.row_five`**: with `ExclusiveDiagonalSix.row_six`, every
  such row has one of `(1,7,8)`, `(31,151,182)`, `(37,1,38)`, `(4921,1,8)`,
  `(1147,64477,65624)`.

**Interface note.** `ExclusiveDiagonal3926DualWeak.weak3_of` asks for `ClassTo (c1 η) P2`. That
hypothesis includes the point `−P₂`, where it would need `c₂/c₁` not to be a cube. The direct
`±P₂` case split here avoids that, so `weak3_of` is not used.

## Scope

- This excludes the twist class `(1,151,26)` of a third scale-133 row. Five classes remain.
- The official existence problem is not decided.
