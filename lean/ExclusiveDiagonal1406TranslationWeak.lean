import ExclusiveDiagonal1406Translation
import ExclusiveDiagonal1406Height

/-! # `Weak3_1406` from the two halves of the 3-isogeny descent

This is the 1406 analog of `ExclusiveDiagonal3926TranslationWeak`. The rational and dual halves of
the descent are stated as two explicit hypotheses:

* `RationalSide1406`: every `P ∈ E₆(ℚ)` is `n•P₁ + t•T + Q`, with `Q = O` or
  `Q = φ̂(a : b : w)` for a primitive point of `H : a³ − b³ = 11248w³` with `w ≠ 0`. This is the
  analog of `ExclusiveDiagonal3926DescentCover.lift_H`.
* `DualClasses1406`: every primitive point of `H` with `w ≠ 0` has dual class
  `c₀ = η²·1406²`, `c₁ = 4(−7229 + 7357η)` or `c₂ = 4(7357 − 7229η)`. These are the classes of
  `O`, `S = P₁ − P₂` and `−S`. This is the analog of
  `ExclusiveDiagonal3926DualClass.dual_class`, with representatives changed by cubes if needed.

`weak3_of_descent` proves `Weak3_1406` from the two. It uses
`ExclusiveDiagonal1406Exact.exact_class0` (class `c₀`), `transl_S` and `transl_mS` (classes
`c₁, c₂`), `x_S` (the points `±S`) and `S_eq` (`S = P₁ − P₂`). -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406TranslationWeak

open WeierstrassCurve NumberField RectangleQuotientRankDual ExclusiveDiagonal1406Curve
  ExclusiveDiagonal1406Height ExclusiveDiagonal1406Translation

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- `η = ζ₃` in `𝓞(ℚ(ζ₃))`. -/
noncomputable abbrev η3 : 𝓞 (CyclotomicField 3 ℚ) :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger

/-- **Rational side of the descent** (open): every point is `n•P₁ + t•T + Q` with `Q` on the cover. -/
def RationalSide1406 : Prop :=
  ∀ P : E6.Point, ∃ n t : ℕ, ∃ Q : E6.Point, P = n • P1 + t • T6 + Q ∧
    (Q = 0 ∨ ∃ (x y : ℚ) (h : E6.Nonsingular x y) (a b w : ℤ), Q = .some x y h ∧
      Primitive a b w ∧ w ≠ 0 ∧ a ^ 3 - b ^ 3 = 11248 * w ^ 3 ∧ x = (a * b : ℚ) / w ^ 2 ∧
      y = ((a : ℚ) ^ 3 + b ^ 3) / (2 * w ^ 3))

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **Dual side of the descent** (open): the three dual classes `c₀, c₁, c₂`. -/
def DualClasses1406 : Prop :=
  ∀ a b w : ℤ, Primitive a b w → w ≠ 0 → a ^ 3 - b ^ 3 = 11248 * w ^ 3 →
    ∃ c γ δ : 𝓞 (CyclotomicField 3 ℚ),
      (c = η3 ^ 2 * 1976836 ∨ c = 4 * (-7229 + 7357 * η3) ∨ c = 4 * (7357 - 7229 * η3)) ∧
      δ ≠ 0 ∧ ((a : 𝓞 (CyclotomicField 3 ℚ)) - b * η3) * δ ^ 3 =
        ((a - b : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * c * γ ^ 3

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **Weak 3-generation from the two halves of the descent.** -/
theorem weak3_of_descent (hR : RationalSide1406) (hD : DualClasses1406) : Weak3_1406 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  intro P
  obtain ⟨n, t, Q, hP, hQ⟩ := hR P
  -- `Q ∈ ℤS + 3E₆(ℚ)`
  obtain ⟨j, R, hQR⟩ : ∃ j : ℤ, ∃ R : E6.Point, Q = j • Sp + (3 : ℕ) • R := by
    rcases hQ with rfl | ⟨x, y, h, a, b, w, rfl, hp, hw, hH, hx, hy⟩
    · exact ⟨0, 0, by simp⟩
    have hab : a ≠ b := by
      rintro rfl
      apply hw
      have : 11248 * w ^ 3 = 0 := by linear_combination -hH
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
        ((mul_eq_zero.mp this).resolve_left (by norm_num))
    by_cases hxS : x = 53183753 / 14884
    · subst hxS
      rcases x_S h with h1 | h1
      · exact ⟨1, 0, by rw [h1]; simp⟩
      · exact ⟨-1, 0, by rw [h1, Sm_eq]; simp⟩
    obtain ⟨c, γ, δ, hc, hδ, he⟩ := hD a b w hp hw hH
    rcases hc with rfl | rfl | rfl
    · obtain ⟨Q', hQ'⟩ := ExclusiveDiagonal1406Exact.exact_class0 hζ h hH hab hx (γ := γ)
        (δ := δ) hδ he
      exact ⟨0, Q', by rw [hQ']; simp⟩
    · obtain ⟨Q', hQ'⟩ := transl_S hζ h hH hw hab hx hy hxS hδ he
      exact ⟨1, Q', by rw [← hQ', Sm_eq]; abel⟩
    · obtain ⟨Q', hQ'⟩ := transl_mS hζ h hH hw hab hx hy hxS hδ he
      exact ⟨-1, Q', by rw [← hQ']; abel⟩
  refine ⟨n + j, -j, t, R, ?_⟩
  rw [hP, hQR, ← S_eq]
  module

/-- `FiniteIndex1406` from the two halves of the descent, by height descent. -/
theorem finiteIndex_of_descent (hR : RationalSide1406) (hD : DualClasses1406) :
    FiniteIndex1406 :=
  finiteIndex_of_weak3 (weak3_of_descent hR hD)

end OMA.SemiMagicCubes.ExclusiveDiagonal1406TranslationWeak

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406TranslationWeak.weak3_of_descent
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406TranslationWeak.finiteIndex_of_descent
