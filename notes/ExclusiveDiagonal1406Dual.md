# Dual descent on `a³ − b³ = 11248 w³`

The integration theorem is `OMA.SemiMagicCubes.ExclusiveDiagonal1406DualClass.dual_classes`.
It has type `ExclusiveDiagonal1406TranslationWeak.DualClasses1406` in the same parent
namespace and can be passed directly to `weak3_of_descent` and `finiteIndex_of_descent`.

Write `X = a − bη`, `A = a − b`, `λ = η − 1`, `π₁₉ = −3 + 2η` and `π₃₇ = −4 + 3η`.
For every primitive point with `w ≠ 0`, `pair_form11248` writes
`X = s η^k 2^n₁ λ^n₂ π₁₉^n₃ π̄₁₉^n₄ π₃₇^n₅ π̄₃₇^n₆ d³` with `s = ±1` and `2 ∤ d`.

- `local2` gives `k + 2n₂ + n₅ + 2n₆ ≡ 2 (mod 3)` from the unit part of `X` modulo 2.
- `local19` gives `2n₃ + n₄ ≡ 2n₅ + n₆ (mod 3)`. It compares the cubic characters of
  `X` at `η ↦ 11` and `η ↦ 7` when `a ≡ b (mod 19)`. When `a ≡ 11b` or `a ≡ 7b`, it
  uses the nonzero reduction and the 19-adic unit part of `A·N(X) = 11248 w³`.
- `class3` uses `X·11248w³ = A·X²X̄` to produce the integral witnesses `γ, δ` with `δ ≠ 0`.
  In the two nontrivial cases it uses
  `4(−7229 + 7357η) = 4π̄₁₉π̄₃₇(9 + 5η)³` and
  `4(7357 − 7229η) = 4ηπ₁₉π₃₇(5 + 9η)³` to get the exact interface representatives.

The four modules were checked in the original environment with Lean 4.33.1. The source hashes and
`#print axioms` output are in [ExclusiveDiagonal1406Dual.log](../evidence/ExclusiveDiagonal1406Dual.log).
`dual_classes` uses `propext`, `Classical.choice` and `Quot.sound`.
