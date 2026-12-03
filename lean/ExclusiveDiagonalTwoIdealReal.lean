import ExclusiveDiagonalWeakTwoTranslation

/-! # The real place of `L = ℚ(θ)`, `θ³ = −784`: `dval P` is positive

`r = −784^{1/3}` is a real root of `X³ + 784` (`r_cube`), and `θ ↦ r` gives `σ : L → ℝ`. For every
`P ∈ E(ℚ)`, `σ (dval P) > 0` (`dval_real_pos`): with `P = (x, y)`,
`(x − r)(x² + xr + r²) = x³ + 784 = y² ≥ 0` and `x² + xr + r² > 0`, so `x ≥ r`, and `x ≠ r`
because `−784` is not a rational cube (`no_cube`). Hence, if `c · dval P` is a square in `L` with
`c ≠ 0`, then `σ c > 0` (`real_sign`): the image of the descent map lies in the classes that are
positive at the real place. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealReal

open Polynomial ExclusiveDiagonalMW ExclusiveDiagonalTorsion ExclusiveDiagonalWeakTwoTranslation

/-- The real cube root of `−784`. -/
noncomputable def r : ℝ := -(784 : ℝ) ^ ((1 : ℝ) / 3)

theorem r_cube : r ^ 3 = -784 := by
  have h : ((784 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 784 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  unfold r
  rw [neg_pow, h]
  norm_num

theorem r_neg : r < 0 := by
  unfold r
  exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _)

/-- The real embedding `θ ↦ r`. -/
noncomputable def σ : L →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) r (by
  change aeval r fθ = 0
  rw [fθ, map_add, map_pow, aeval_X, aeval_C, r_cube, map_ofNat, neg_add_cancel])

theorem σ_theta : σ θ = r := AdjoinRoot.lift_root _

theorem σ_ι (q : ℚ) : σ (ι q) = q := by
  rw [show σ (ι q) = algebraMap ℚ ℝ q from AdjoinRoot.lift_of _, eq_ratCast]

/-- **Positivity at the real place.** `σ (dval P) > 0` for every rational point `P`. -/
theorem dval_real_pos (P : E.Point) : 0 < σ (dval P) := by
  rcases P with _ | ⟨x, y, h⟩
  · show 0 < σ 1
    rw [map_one]
    exact one_pos
  rw [dval_some, map_sub, σ_ι, σ_theta]
  have hne : (x : ℝ) ≠ r := by
    intro hx
    apply no_cube (x := x) (c := -784) (Or.inl rfl)
    have h3 : ((x ^ 3 : ℚ) : ℝ) = ((-784 : ℚ) : ℝ) := by
      push_cast
      rw [hx, r_cube]
    exact_mod_cast h3
  have hq : 0 < (x : ℝ) ^ 2 + x * r + r ^ 2 := by
    nlinarith [sq_nonneg ((x : ℝ) + r / 2), r_neg]
  have hprod : ((x : ℝ) - r) * ((x : ℝ) ^ 2 + x * r + r ^ 2) = (y : ℝ) ^ 2 := by
    have e : (y : ℝ) ^ 2 = (x : ℝ) ^ 3 + 784 := by exact_mod_cast eqn h
    rw [e]
    linear_combination -r_cube
  have hnn : 0 ≤ (x : ℝ) - r := by
    by_contra hneg
    have hlt := mul_neg_of_neg_of_pos (not_le.mp hneg) hq
    rw [hprod] at hlt
    exact absurd hlt (not_lt.mpr (sq_nonneg _))
  exact lt_of_le_of_ne hnn (Ne.symm (sub_ne_zero.mpr hne))

/-- **Sign condition at the real place.** If `c ≠ 0` and `c · dval P` is a square in `L`, then
`σ c > 0`. -/
theorem real_sign {c : L} (hc : c ≠ 0) (P : E.Point) (h : ∃ s : L, c * dval P = s ^ 2) :
    0 < σ c := by
  obtain ⟨s, hs⟩ := h
  have e := congrArg σ hs
  rw [map_mul, map_pow] at e
  rcases lt_or_gt_of_ne ((map_ne_zero σ).mpr hc) with hneg | hpos
  · have hlt := mul_neg_of_neg_of_pos hneg (dval_real_pos P)
    rw [e] at hlt
    exact absurd hlt (not_lt.mpr (sq_nonneg _))
  · exact hpos

end OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealReal

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealReal.r_cube
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealReal.r_neg
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealReal.σ_theta
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealReal.σ_ι
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealReal.dval_real_pos
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealReal.real_sign
