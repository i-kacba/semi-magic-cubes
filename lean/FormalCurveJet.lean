import TangentGridRigidity
import AdditiveGrid

/-! The second-order restriction on a grid over a formal power series ring. -/

namespace OMA.SemiMagicCubes.TangentGridRigidity

variable {K : Type*} [Field K]

/-- Entrywise coefficient of the local parameter. -/
noncomputable def coefficientGrid (s : Fin 3 → Fin 3 → PowerSeries K) (n : ℕ) (i j : Fin 3) : K :=
  PowerSeries.coeff n (s i j)

private theorem cube_coeffs (s : PowerSeries K) :
    PowerSeries.coeff 0 (s^3) = (PowerSeries.coeff 0 s)^3 ∧
    PowerSeries.coeff 1 (s^3) = 3*((PowerSeries.coeff 0 s)^2*PowerSeries.coeff 1 s) ∧
    PowerSeries.coeff 2 (s^3) = 3*(PowerSeries.coeff 0 s*(PowerSeries.coeff 1 s)^2 +
      (PowerSeries.coeff 0 s)^2*PowerSeries.coeff 2 s) := by
  have h0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0,0)} := by decide
  have h1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  have h2 : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  refine ⟨?_,?_,?_⟩ <;> simp [pow_succ,PowerSeries.coeff_mul,h0,h1,h2] <;> ring

/-- The first three coefficients of an actual formal curve satisfy the jet equations. -/
theorem formal_curve_jet [CharZero K] (s : Fin 3 → Fin 3 → PowerSeries K)
    (curve : ∀ i j, s i j ^ 3 + s 0 0 ^ 3 = s i 0 ^ 3 + s 0 j ^ 3) (i j : Fin 3) :
    Polynomial.X^3 ∣ rectanglePoly (coefficientGrid s 0) (coefficientGrid s 1)
      (coefficientGrid s 2) i j := by
  have eq (n : ℕ) : PowerSeries.coeff n (s i j ^ 3) + PowerSeries.coeff n (s 0 0 ^ 3) =
      PowerSeries.coeff n (s i 0 ^ 3) + PowerSeries.coeff n (s 0 j ^ 3) := by
    simpa only [map_add] using congrArg (PowerSeries.coeff n) (curve i j)
  apply (X_pow_three_dvd_rectanglePoly_iff _ _ _ i j).mpr
  unfold coefficientGrid
  have c0 := eq 0
  have c1 := eq 1
  have c2 := eq 2
  simp only [(cube_coeffs _).1] at c0
  simp only [(cube_coeffs _).2.1, ← mul_add] at c1
  simp only [(cube_coeffs _).2.2, ← mul_add] at c2
  exact ⟨c0, mul_left_cancel₀ (by norm_num : (3:K)≠0) c1,
    mul_left_cancel₀ (by norm_num : (3:K)≠0) c2⟩

/-- The constant, linear and quadratic coefficients of an immersed formal grid curve are
linearly independent at a base point with nonzero entries and pairwise distinct cubes. -/
theorem formal_curve_coefficients_independent [CharZero K]
    (s : Fin 3 → Fin 3 → PowerSeries K)
    (curve : ∀ i j, s i j ^ 3 + s 0 0 ^ 3 = s i 0 ^ 3 + s 0 j ^ 3)
    (base : ∀ i j, coefficientGrid s 0 i j ≠ 0)
    (distinct : Function.Injective2 fun i j => (coefficientGrid s 0 i j)^3)
    (immersed : ¬∃ l : K, ∀ i j, coefficientGrid s 1 i j = l * coefficientGrid s 0 i j)
    {α β γ : K} (relation : ∀ i j, α * coefficientGrid s 0 i j + β * coefficientGrid s 1 i j +
      γ * coefficientGrid s 2 i j = 0) : α=0 ∧ β=0 ∧ γ=0 :=
  jet_linearIndependent base distinct (formal_curve_jet s curve) immersed relation

private def reindex {R : Type*} (m : Fin 3 → Fin 3 → R) (i j : Fin 3) : R :=
  m (cell.symm (i,j)).1 (cell.symm (i,j)).2

/-- The event's equal-sum equations give the additive rectangles over any commutative ring. -/
private theorem reindex_rectangles {R : Type*} [CommRing R] (m : Fin 3 → Fin 3 → R)
    {t : R} (row : ∀ i, ∑ j, m i j = t) (col : ∀ j, ∑ i, m i j = t) (i j : Fin 3) :
    reindex m i j + reindex m 0 0 = reindex m i 0 + reindex m 0 j := by
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  have c0 := col 0
  have c1 := col 1
  have c2 := col 2
  simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2
  fin_cases i <;> fin_cases j
  · rfl
  · exact add_comm _ _
  · exact add_comm _ _
  · rfl
  · change m 1 2 + m 1 0 = m 2 1 + m 0 1
    linear_combination r1-c1
  · change m 0 0 + m 1 0 = m 2 1 + m 2 2
    linear_combination c0-r2
  · rfl
  · change m 2 0 + m 1 0 = m 0 2 + m 0 1
    linear_combination c0-r0
  · change m 1 1 + m 1 0 = m 0 2 + m 2 2
    linear_combination r1-c2

/-- The same coefficient independence in the original square's row and column coordinates. -/
theorem semimagic_series_independent [CharZero K] (s : Fin 3 → Fin 3 → PowerSeries K)
    {t : PowerSeries K} (row : ∀ i, ∑ j, s i j ^ 3 = t) (col : ∀ j, ∑ i, s i j ^ 3 = t)
    (base : ∀ i j, coefficientGrid s 0 i j ≠ 0)
    (distinct : Function.Injective2 fun i j => (coefficientGrid s 0 i j)^3)
    (immersed : ¬∃ l : K, ∀ i j, coefficientGrid s 1 i j = l * coefficientGrid s 0 i j)
    {α β γ : K} (relation : ∀ i j, α * coefficientGrid s 0 i j + β * coefficientGrid s 1 i j +
      γ * coefficientGrid s 2 i j = 0) : α=0 ∧ β=0 ∧ γ=0 := by
  apply formal_curve_coefficients_independent (reindex s)
    (reindex_rectangles (fun i j => s i j ^ 3) row col) (fun _ _ => base _ _) _ _ (fun _ _ => relation _ _)
  · intro i k j l h
    obtain ⟨h₁,h₂⟩ := distinct h
    have e : (i,j) = (k,l) := cell.symm.injective (Prod.ext h₁ h₂)
    exact Prod.mk.inj e
  · rintro ⟨l,h⟩
    apply immersed
    refine ⟨l,fun i j => ?_⟩
    obtain ⟨⟨a,b⟩,hp⟩ := cell.symm.surjective (i,j)
    simpa only [coefficientGrid,reindex,hp] using h a b

#print axioms semimagic_series_independent

#print axioms formal_curve_jet
#print axioms formal_curve_coefficients_independent

end OMA.SemiMagicCubes.TangentGridRigidity
