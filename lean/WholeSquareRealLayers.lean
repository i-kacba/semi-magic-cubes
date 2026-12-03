import Mathlib

/-! A real-place counting estimate for additive grids with a positive corner.
Each low-value rectangle from the two axes fits inside the grid sublevel set
at twice its threshold. -/
namespace OMA.SemiMagicCubes.WholeSquareRealLayers

open Finset
noncomputable section

def axis (u : Fin 3 → ℝ) (t : ℝ) := univ.filter fun i => u i ≤ t

def sublevel (g : Fin 3 → Fin 3 → ℝ) (t : ℝ) :=
  univ.filter fun z : Fin 3 × Fin 3 => g z.1 z.2 < t

def defect (u v : Fin 3 → ℝ) (t : ℝ) : ℕ :=
  ((axis u t).card - 1)*((axis v t).card - 1)

private theorem full {u : Fin 3 → ℝ} {t : ℝ} (h : (axis u t).card = 3) (i : Fin 3) :
    u i ≤ t :=
  card_filter_eq_iff.mp (by simpa [axis] using h) i (mem_univ _)

theorem real_layer {g : Fin 3 → Fin 3 → ℝ} {u v : Fin 3 → ℝ} {w t : ℝ}
    (hw : 0 < w) (grid : ∀ i j, g i j + w = u i + v j)
    (proper : ∃ i j, 2*t ≤ g i j) :
    3*defect u v t ≤ (sublevel g (2*t)).card := by
  have bound {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) (h : ¬ (a=3 ∧ b=3)) :
      3*((a-1)*(b-1)) ≤ a*b := by
    interval_cases a <;> interval_cases b <;> norm_num at *
  apply le_trans (bound (a:=(axis u t).card) (b:=(axis v t).card)
    (by simpa using (axis u t).card_le_univ) (by simpa using (axis v t).card_le_univ) ?_)
  · rw [← card_product]
    apply card_le_card
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_univ _, by linarith [(mem_filter.mp hi).2,(mem_filter.mp hj).2,grid i j]⟩
  · rintro ⟨hu,hv⟩
    obtain ⟨i,j,hi⟩ := proper
    linarith [full hu i,full hv j,grid i j]

/-- Every finite collection of real thresholds below half the maximum obeys
the same estimate. Repeated thresholds are allowed. -/
theorem real_layers {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    {g : Fin 3 → Fin 3 → ℝ} {u v : Fin 3 → ℝ} {w : ℝ}
    (hw : 0 < w) (grid : ∀ i j, g i j + w = u i + v j)
    (proper : ∀ l ∈ s, ∃ i j, 2*t l ≤ g i j) :
    3*(∑ l ∈ s, defect u v (t l)) ≤ ∑ l ∈ s, (sublevel g (2*t l)).card := by
  rw [mul_sum]
  exact sum_le_sum fun l hl => real_layer hw grid (proper l hl)

#print axioms real_layer
#print axioms real_layers
end
end OMA.SemiMagicCubes.WholeSquareRealLayers
