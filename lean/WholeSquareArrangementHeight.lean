import WholeSquareFlats

/-! Arithmetic of the height comparison on the wonderful model of the additive
grid. The geometric inputs (blow-up and projection heights) are stated in
WholeSquareArrangementHeight.md. -/

namespace OMA.SemiMagicCubes.WholeSquareArrangementHeight

open Finset
open WholeSquareFlats

/-- Each complete residue block contributes its cycle rank. The two
subtracted terms count its two-by-three and three-by-two strips. -/
theorem proper_block_incidence (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3)
    (proper : ¬ (a = 3 ∧ b = 3)) :
    (a - 1) * (b - 1) + (if b = 3 then a.choose 2 else 0) +
      (if a = 3 then b.choose 2 else 0) = a.choose 2 * b.choose 2 := by
  interval_cases a <;> interval_cases b <;> norm_num [Nat.choose] at *

/-- Reorder the total transforms using their incidence coefficients. In the
arrangement, each row of either incidence matrix is the indicator that the
flat lies in the relevant rectangle or strip center. -/
theorem projection_regroup {F R T : Type*} [Fintype F] [Fintype R] [Fintype T]
    (rect : R → F → ℝ) (strip : T → F → ℝ) (defect value : F → ℝ)
    (coeff : ∀ f, defect f + (∑ t, strip t f) = ∑ r, rect r f) :
    (∑ r, ∑ f, rect r f * value f) - (∑ t, ∑ f, strip t f * value f) =
      ∑ f, defect f * value f := by
  rw [Finset.sum_comm (f := fun r f => rect r f * value f),
    Finset.sum_comm (f := fun t f => strip t f * value f), ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  rw [← sum_mul, ← sum_mul, ← sub_mul, ← coeff]
  ring

/-- Counting occupied thresholds recovers the valuation of a gcd from the
minimum valuation of its entries. -/
theorem count_thresholds (m N : ℕ) (bound : m ≤ N) :
    (∑ n ∈ range N, if n + 1 ≤ m then 1 else 0) = m := by
  have truncate : (∑ n ∈ range m, if n + 1 ≤ m then 1 else 0) =
      ∑ n ∈ range N, if n + 1 ≤ m then 1 else 0 := by
    apply sum_subset (range_mono bound)
    intro n _ outside
    simp only [mem_range] at outside
    exact if_neg (by omega)
  rw [← truncate]
  calc
    _ = ∑ _n ∈ range m, 1 := by
      apply sum_congr rfl
      intro n hn
      exact if_pos (by simpa using Nat.succ_le_of_lt (mem_range.mp hn))
    _ = m := by simp

/-- The projective-height formula gives a rectangular contribution equal to the
smallest weight in the rectangle. In a monotone matrix this is the lower
right corner, used once for each choice of upper left corner. -/
noncomputable def rectangleSum (w : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, (i.val : ℝ) * (j.val : ℝ) * w i j

noncomputable def stripSum (w : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, (i.val : ℝ) * (w i 2 + w 2 i)

noncomputable def archMass (w : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j

theorem arch_correction_exact (w : Fin 3 → Fin 3 → ℝ) :
    rectangleSum w - stripSum w = w 1 1 + w 1 2 + w 2 1 := by
  norm_num [rectangleSum, stripSum, Fin.sum_univ_three]
  ring

private theorem arch_mass_lower (w : Fin 3 → Fin 3 → ℝ)
    (row : ∀ i j k, j ≤ k → w i k ≤ w i j)
    (col : ∀ i j k, i ≤ k → w k j ≤ w i j) (last : 0 ≤ w 2 2) :
    4 * w 1 1 + 2 * w 1 2 + 2 * w 2 1 ≤ archMass w := by
  simp only [archMass, Fin.sum_univ_three]
  linarith [row 1 0 1 (by decide), col 0 1 1 (by decide),
    row 0 0 1 (by decide), col 0 2 1 (by decide), row 2 0 1 (by decide)]

theorem arch_correction_bound (w : Fin 3 → Fin 3 → ℝ)
    (row : ∀ i j k, j ≤ k → w i k ≤ w i j)
    (col : ∀ i j k, i ≤ k → w k j ≤ w i j) (last : 0 ≤ w 2 2) :
    8 * (rectangleSum w - stripSum w) ≤ 3 * archMass w := by
  rw [arch_correction_exact]
  linarith [arch_mass_lower w row col last,
    row 1 1 2 (by decide), col 1 1 2 (by decide)]

theorem arch_correction_refined (w : Fin 3 → Fin 3 → ℝ) (c : ℝ)
    (row : ∀ i j k, j ≤ k → w i k ≤ w i j)
    (col : ∀ i j k, i ≤ k → w k j ≤ w i j) (last : 0 ≤ w 2 2)
    (small : w 1 2 ≤ c ∨ w 2 1 ≤ c) :
    3 * (rectangleSum w - stripSum w) ≤ archMass w + c := by
  rw [arch_correction_exact]
  have low := arch_mass_lower w row col last
  rcases small with small | small
  · linarith [col 1 1 2 (by decide)]
  · linarith [row 1 1 2 (by decide)]

/-- Applied to the two near-corner entries of a positive additive grid.
Their sum is the largest entry plus the central entry. -/
theorem arch_one_log_small {M a b : ℝ} (hM : 0 < M) (ha : 0 < a) (hb : 0 < b)
    (sum : M ≤ a + b) :
    Real.log (M / a) ≤ Real.log 2 ∨ Real.log (M / b) ≤ Real.log 2 := by
  by_cases large : M / 2 ≤ a
  · exact Or.inl (Real.log_le_log (div_pos hM ha)
      ((div_le_iff₀ ha).2 (by linarith)))
  · exact Or.inr (Real.log_le_log (div_pos hM hb)
      ((div_le_iff₀ hb).2 (by linarith)))

/-- The finite-place layer inequality, weighted by a nonnegative real local
weight. The geometric calculation identifies these defect layers with the
exceptional correction. -/
theorem finite_place_budget (u v : Fin 3 → ℤ) (roots : Fin 3 → Fin 3 → ℤ)
    (grid : ∀ i j, v j - u i = (roots i j)^3) (p N : ℕ) (hN : 3 ≤ N)
    (unit : ∃ i j, ¬ (p : ℤ) ∣ v j - u i) (hit : ∃ i j, (p : ℤ) ∣ roots i j)
    (weight : ℝ) (hw : 0 ≤ weight) :
    weight * (1 + ∑ n ∈ range N, (residueDefect u v (p^(n+1)) : ℝ)) ≤
      (7/18) * (weight * ∑ n ∈ range N, ((residueCells u v (p^(n+1))).card : ℝ)) := by
  have hn := cube_grid_local_bound u v roots grid p N hN unit hit
  have hr : (18 : ℝ) + 18 * (∑ n ∈ range N, (residueDefect u v (p^(n+1)) : ℝ)) ≤
      7 * (∑ n ∈ range N, ((residueCells u v (p^(n+1))).card : ℝ)) := by
    exact_mod_cast hn
  have bound : 1 + (∑ n ∈ range N, (residueDefect u v (p^(n+1)) : ℝ)) ≤
      (7/18) * (∑ n ∈ range N, ((residueCells u v (p^(n+1))).card : ℝ)) := by
    linarith
  calc
    _ ≤ weight * ((7/18) * (∑ n ∈ range N,
        ((residueCells u v (p^(n+1))).card : ℝ))) := mul_le_mul_of_nonneg_left bound hw
    _ = _ := by ring

/-- Assembly with the product formula, following the height identifications
in the written note. The real-place estimate leaves a spare term. -/
theorem total_budget {h finiteMass archMass finiteCost archCost : ℝ}
    (product : finiteMass + archMass = 9 * h)
    (finite : finiteCost ≤ (7/18) * finiteMass)
    (arch : 8 * archCost ≤ 3 * archMass) :
    finiteCost + archCost + archMass / 72 ≤ (7/2) * h := by linarith

/-- The complete arithmetic comparison. Use the primes dividing at least
one cell, their logarithmic weights, and a threshold cutoff above every
cell valuation. The product formula is supplied as `product`. -/
theorem arrangement_budget (primes : Finset ℕ) (u v : Fin 3 → ℤ)
    (roots : Fin 3 → Fin 3 → ℤ) (grid : ∀ i j, v j - u i = (roots i j)^3)
    (N : ℕ) (hN : 3 ≤ N)
    (unit : ∀ p ∈ primes, ∃ i j, ¬ (p : ℤ) ∣ v j - u i)
    (hit : ∀ p ∈ primes, ∃ i j, (p : ℤ) ∣ roots i j)
    (weight : ℕ → ℝ) (hw : ∀ p ∈ primes, 0 ≤ weight p)
    (w : Fin 3 → Fin 3 → ℝ)
    (row : ∀ i j k, j ≤ k → w i k ≤ w i j)
    (col : ∀ i j k, i ≤ k → w k j ≤ w i j) (last : 0 ≤ w 2 2)
    (h : ℝ)
    (product : (∑ p ∈ primes, weight p *
        ∑ n ∈ range N, ((residueCells u v (p^(n+1))).card : ℝ)) + archMass w = 9 * h) :
    (∑ p ∈ primes, weight p * (1 + ∑ n ∈ range N, (residueDefect u v (p^(n+1)) : ℝ))) +
      (rectangleSum w - stripSum w) + archMass w / 72 ≤ (7/2) * h := by
  apply total_budget product _ (arch_correction_bound w row col last)
  rw [mul_sum]
  exact sum_le_sum fun p hp => finite_place_budget u v roots grid p N hN
    (unit p hp) (hit p hp) (weight p) (hw p hp)

/-- The lower bound is the arrangement-specific input from truncated Vojta,
with the correction and bounded height-model errors moved to the right. -/
theorem height_margin {h cost ε C : ℝ} (he : ε < 1/2)
    (budget : cost ≤ (7/2) * h) (arithmetic : (4 - ε) * h ≤ cost + C) :
    h ≤ C / (1/2 - ε) := by
  apply (le_div_iff₀ (by linarith : 0 < 1/2 - ε)).2
  linarith

#print axioms proper_block_incidence
#print axioms projection_regroup
#print axioms count_thresholds
#print axioms arch_correction_exact
#print axioms arch_correction_bound
#print axioms arch_correction_refined
#print axioms arch_one_log_small
#print axioms finite_place_budget
#print axioms total_budget
#print axioms arrangement_budget
#print axioms height_margin

end OMA.SemiMagicCubes.WholeSquareArrangementHeight
