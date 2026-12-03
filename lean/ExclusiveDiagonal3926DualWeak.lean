import ExclusiveDiagonal3926DualClass

/-! # `Weak3` for `y² = x³ + 15704²` from the three dual-class statements

`ExclusiveDiagonal3926DualClass.descent_interface` leaves exactly three algebraic inputs, one for
each surviving dual class on `H : a³ − b³ = 31408 w³`. `ClassTo c S` says: every point
`φ̂(a : b : w)` of dual class `c` lies in `S + 3E(ℚ)`. This file proves, with no further
hypothesis:

* `weak3_of`: `ClassTo c₀ O`, `ClassTo c₁ P₂` and `ClassTo c₂ (−P₂)` give
  `Weak3 : E(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E(ℚ)`.

`ClassTo c₀ O` is trivial-class exactness. `ClassTo c₁ P₂` and `ClassTo c₂ (−P₂)` are the
translations by `∓P₂`; `reps` shows that `P₂` and `−P₂` themselves have classes `c₁` and `c₂`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926DualWeak

open NumberField RectangleQuotientRankDual ExclusiveDiagonal3926Descent
  ExclusiveDiagonal3926DualClass

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- `η = ζ₃` in `𝓞(ℚ(ζ₃))`. -/
noncomputable abbrev eta3 : 𝓞 (CyclotomicField 3 ℚ) :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger

set_option backward.isDefEq.respectTransparency false in
/-- Every point `φ̂(a : b : w)` of `E` whose dual class is `c` lies in `S + 3E(ℚ)`. -/
def ClassTo (c : 𝓞 (CyclotomicField 3 ℚ)) (S : E.Point) : Prop :=
  ∀ (x y : ℚ) (h : E.Nonsingular x y) (a b w : ℤ), Primitive a b w → w ≠ 0 →
    a ^ 3 - b ^ 3 = 31408 * w ^ 3 → x = (a * b : ℚ) / w ^ 2 →
    y = ((a : ℚ) ^ 3 + b ^ 3) / (2 * w ^ 3) →
    ∀ γ δ : 𝓞 (CyclotomicField 3 ℚ), δ ≠ 0 →
      ((a : 𝓞 (CyclotomicField 3 ℚ)) - b * eta3) * δ ^ 3 =
        ((a - b : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * c * γ ^ 3 →
      ∃ R : E.Point, WeierstrassCurve.Affine.Point.some x y h = S + (3 : ℕ) • R

/-- `E(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E(ℚ)`. -/
def Weak3 : Prop :=
  ∀ P : E.Point, ∃ i j : ℤ, ∃ t : ℕ, ∃ R : E.Point, P = i • P1 + j • P2 + t • T + (3 : ℕ) • R

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **`Weak3` from the three dual-class statements.** -/
theorem weak3_of (h0 : ClassTo (c0 eta3) 0) (h1 : ClassTo (c1 eta3) P2)
    (h2 : ClassTo (c2 eta3) (-P2)) : Weak3 := by
  intro P
  obtain ⟨n, t, Q, hP, hQ⟩ := descent_interface P
  rcases hQ with rfl | ⟨x, y, h, a, b, w, hQ, hp, hw, hH, hx, hy, c, γ, δ, hc, hδ, he⟩
  · exact ⟨n, 0, t, 0, by rw [hP]; module⟩
  · rcases hc with rfl | rfl | rfl
    · obtain ⟨R, hR⟩ := h0 x y h a b w hp hw hH hx hy γ δ hδ he
      exact ⟨n, 0, t, R, by rw [hP, hQ, hR]; module⟩
    · obtain ⟨R, hR⟩ := h1 x y h a b w hp hw hH hx hy γ δ hδ he
      exact ⟨n, 1, t, R, by rw [hP, hQ, hR]; module⟩
    · obtain ⟨R, hR⟩ := h2 x y h a b w hp hw hH hx hy γ δ hδ he
      exact ⟨n, -1, t, R, by rw [hP, hQ, hR]; module⟩

end OMA.SemiMagicCubes.ExclusiveDiagonal3926DualWeak

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualWeak.weak3_of
