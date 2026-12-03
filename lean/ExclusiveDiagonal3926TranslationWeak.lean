import ExclusiveDiagonal3926Translation
import ExclusiveDiagonal3926DualClass
import ExclusiveDiagonal3926HeightRow

/-! # `Weak3` and the class `(1,151,26)` on `y² = x³ + 16·3926²`

The pieces fit together as follows.

* `ExclusiveDiagonal3926DualClass.descent_interface` (dual worker) writes every `P ∈ E₃(ℚ)` as
  `n•P₁ + t•T + Q`. Here `Q = O`, or `Q = φ̂(a : b : w)` with dual class `c₀`, `c₁` or `c₂` in the
  dual worker's representatives `c₀ = η²·3926²`, `c₁ = 4η²·π̄₁₃π₁₅₁`, `c₂ = 4η²·π₁₃π̄₁₅₁`.
* `conv1`, `conv2` change representatives by explicit cubes:
  - `216·c₁ = 12(−35 + 53η)·(−2 + 2η)³`;
  - `216·c₂·(1 + η)³ = 12(53 − 35η)·(−2 + 2η)³`.
* Then:
  - class `c₀` gives `Q ∈ 3E` (`ExclusiveDiagonal3926Exact.exact_class0`);
  - class `c₁` gives `Q − P₂ ∈ 3E` (`ExclusiveDiagonal3926Translation.transl_P2`);
  - class `c₂` gives `Q + P₂ ∈ 3E` (`transl_mP2`).
* The points with `x = x(P₂)` are `±P₂` and are handled directly (`x_P2`). No class distinctness
  is needed. This mirrors `ExclusiveDiagonalTranslation.kernel_three` for `y² = x³ + 784`.

Results:
* `weak3 : Weak3_3926`;
* `finiteIndex3926 : FiniteIndex3926`, by height descent (`ExclusiveDiagonal3926Height`);
* `row_not_1_151_26`: no scale-133 row has exclusive decomposition `(1,151,26)`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926TranslationWeak

open WeierstrassCurve NumberField RectangleQuotientRankDual RowLabelDenominators
  ExclusiveDiagonal3926Sieve ExclusiveDiagonal3926Height ExclusiveDiagonal3926Translation
  ExclusiveDiagonal3926DualClass ExclusiveDiagonal3926Dual

section Conv

variable {R : Type*} [CommRing R] {z : R}

/-- `c₁` and `12(−35 + 53η)` differ by the cube `(−2 + 2η)³/216`. -/
lemma conv1 (hz : z ^ 2 + z + 1 = 0) : 216 * c1 z = 12 * (-35 + 53 * z) * (-2 + 2 * z) ^ 3 := by
  simp only [c1, ev, p13b, p151]
  push_cast
  linear_combination (-3360 + 18528 * z - 9408 * z ^ 2) * hz

/-- `c₂` and `12(53 − 35η)` differ by the cube `(−2 + 2η)³/(216(1 + η)³)`. -/
lemma conv2 (hz : z ^ 2 + z + 1 = 0) :
    216 * c2 z * (1 + z) ^ 3 = 12 * (53 - 35 * z) * (-2 + 2 * z) ^ 3 := by
  simp only [c2, ev, p13, p151b]
  push_cast
  linear_combination (5088 - 23712 * z + 80256 * z ^ 2 + 38016 * z ^ 3 - 7776 * z ^ 4 -
    4320 * z ^ 5) * hz

end Conv

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **Weak 3-generation**: `E₃(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E₃(ℚ)`. -/
theorem weak3 : Weak3_3926 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hrel := RectangleQuotientRankFactorization.eta_rel hζ
  intro P
  obtain ⟨n, t, Q, hP, hQ⟩ := descent_interface P
  have eP1 : ExclusiveDiagonal3926Descent.P1 = P1 := rfl
  have eT : ExclusiveDiagonal3926Descent.T = T3 := rfl
  rw [eP1, eT] at hP
  -- `Q ∈ ℤP₂ + 3E₃(ℚ)`
  obtain ⟨j, R, hR⟩ : ∃ j : ℤ, ∃ R : E3.Point, Q = j • P2 + (3 : ℕ) • R := by
    rcases hQ with rfl | ⟨x, y, h, a, b, w, rfl, -, hw, hH, hx, hy, c, γ, δ, hc, hδ, he⟩
    · exact ⟨0, 0, by simp⟩
    have hab : a ≠ b := by
      rintro rfl
      apply hw
      have : 31408 * w ^ 3 = 0 := by linear_combination -hH
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
        ((mul_eq_zero.mp this).resolve_left (by norm_num))
    by_cases hxS : x = 7420 / 9
    · subst hxS
      rcases x_P2 h with h1 | h1
      · exact ⟨1, 0, by rw [h1]; simp⟩
      · exact ⟨-1, 0, by rw [h1, P2m_eq]; simp⟩
    rcases hc with rfl | rfl | rfl
    · obtain ⟨Q', hQ'⟩ := ExclusiveDiagonal3926Exact.exact_class0 hζ h hH hab hx (γ := γ)
        (δ := δ) hδ (by rw [he, c0]; ring)
      exact ⟨0, Q', by rw [hQ']; simp⟩
    · have k := conv1 hrel
      obtain ⟨Q', hQ'⟩ := transl_P2 hζ h hH hw hab hx hy hxS
        (mul_ne_zero (by norm_num) hδ : (6 : 𝓞 (CyclotomicField 3 ℚ)) * δ ≠ 0)
        (γ := (-2 + 2 * hζ.toInteger) * γ)
        (by linear_combination 216 * he + ((a - b : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * γ ^ 3 * k)
      exact ⟨1, Q', by rw [← hQ', P2m_eq]; abel⟩
    · have k := conv2 hrel
      have h1η : (1 + hζ.toInteger : 𝓞 (CyclotomicField 3 ℚ)) ≠ 0 := by
        intro h0
        have e : (hζ.toInteger : 𝓞 (CyclotomicField 3 ℚ)) = -1 := by linear_combination h0
        rw [e] at hrel
        norm_num at hrel
      obtain ⟨Q', hQ'⟩ := transl_mP2 hζ h hH hw hab hx hy hxS
        (mul_ne_zero (mul_ne_zero (by norm_num) h1η) hδ :
          (6 : 𝓞 (CyclotomicField 3 ℚ)) * (1 + hζ.toInteger) * δ ≠ 0)
        (γ := (-2 + 2 * hζ.toInteger) * γ)
        (by linear_combination 216 * (1 + (hζ.toInteger : 𝓞 (CyclotomicField 3 ℚ))) ^ 3 * he +
          ((a - b : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * γ ^ 3 * k)
      exact ⟨-1, Q', by rw [← hQ']; abel⟩
  exact ⟨n, j, t, R, by rw [hP, hR, natCast_zsmul]; abel⟩

/-- **Every rational point of `E₃` has a positive multiple in `ℤP₁ + ℤP₂ + ℕT`.** -/
theorem finiteIndex3926 : FiniteIndex3926 := finiteIndex_of_weak3 weak3

/-- **No scale-133 row has exclusive decomposition `(1,151,26)`.** -/
theorem row_not_1_151_26 (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (1, 151, 26) :=
  ExclusiveDiagonal3926HeightRow.row_not_1_151_26_of_weak3 weak3 r hH hK

end OMA.SemiMagicCubes.ExclusiveDiagonal3926TranslationWeak

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926TranslationWeak.conv1
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926TranslationWeak.conv2
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926TranslationWeak.weak3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926TranslationWeak.finiteIndex3926
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926TranslationWeak.row_not_1_151_26
