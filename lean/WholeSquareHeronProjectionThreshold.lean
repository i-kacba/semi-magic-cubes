import Mathlib

/-! Coordinate-mask budgets for Habegger on the projected Heron variety. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronProjectionThreshold

abbrev Mask := Fin 512

def readings (mask : Mask) : List (Fin 9) :=
  (List.finRange 9).filter (fun edge => mask.val.testBit edge.val)

/-- The nine rectangles and the six complements of perfect matchings.
These are the simple cycles of the labelled row-column graph. -/
def cycles : List (List (Fin 9)) :=
  [[0, 1, 3, 4], [0, 2, 3, 5], [1, 2, 4, 5],
   [0, 1, 6, 7], [0, 2, 6, 8], [1, 2, 7, 8],
   [3, 4, 6, 7], [3, 5, 6, 8], [4, 5, 7, 8],
   [1, 2, 3, 5, 6, 7], [1, 2, 3, 4, 6, 8],
   [0, 2, 4, 5, 6, 7], [0, 2, 3, 4, 7, 8],
   [0, 1, 4, 5, 6, 8], [0, 1, 3, 5, 7, 8]]

def cycleCost (mask : Mask) (cycle : List (Fin 9)) : ℕ :=
  (cycle.filter (fun edge => mask.val.testBit edge.val)).length

/-- The minimum retained support of any simple cycle, including zero
when the omitted mask contains a cycle. -/
def cycleOverlap (mask : Mask) : ℕ :=
  cycles.foldl (fun cost cycle => min cost (cycleCost mask cycle)) 9

def maskCount (readCount overlap : ℕ) : ℕ :=
  ((List.finRange 512).filter (fun mask =>
    decide ((readings mask).length = readCount ∧ cycleOverlap mask = overlap))).length

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Complete table for masks whose complement is a forest. -/
theorem mask_census :
    maskCount 4 1 = 81 ∧ maskCount 5 1 = 108 ∧ maskCount 5 2 = 9 ∧
    maskCount 6 1 = 36 ∧ maskCount 6 2 = 48 ∧
    maskCount 7 2 = 36 ∧ maskCount 8 3 = 9 ∧ maskCount 9 4 = 1 ∧
    ∀ mask : Mask, 0 < cycleOverlap mask →
      ((readings mask).length, cycleOverlap mask) = (4,1) ∨
      ((readings mask).length, cycleOverlap mask) = (5,1) ∨
      ((readings mask).length, cycleOverlap mask) = (5,2) ∨
      ((readings mask).length, cycleOverlap mask) = (6,1) ∨
      ((readings mask).length, cycleOverlap mask) = (6,2) ∨
      ((readings mask).length, cycleOverlap mask) = (7,2) ∨
      ((readings mask).length, cycleOverlap mask) = (8,3) ∨
      ((readings mask).length, cycleOverlap mask) = (9,4) := by
  decide +kernel

/-- There is an admissible numerical index precisely below the overlap
bound. The geometric threshold is supplied in the written argument. -/
theorem index_criterion {n k r : ℕ} (overlap : k ≤ n) :
    (∃ s : ℕ, n + 1 ≤ s + k ∧ s + r ≤ n) ↔ r + 1 ≤ k := by
  constructor
  · rintro ⟨s, lower, upper⟩
    omega
  · intro retained
    refine ⟨n+1-k, ?_, ?_⟩ <;> omega

/-- A proper forest mask meeting the numerical test can leave at
most rank five in the original tuple, even if every omitted mark
contributes an independent direction. -/
theorem full_rank_limit (mask : Mask) {r retained s : ℕ}
    (positive : 0 < cycleOverlap mask) (proper : (readings mask).length < 9)
    (lift : r ≤ retained + (9 - (readings mask).length))
    (geometric : (readings mask).length + 1 ≤ s + cycleOverlap mask)
    (subgroup : s + retained ≤ (readings mask).length) : r ≤ 5 := by
  rcases mask_census.2.2.2.2.2.2.2.2 mask positive with
    h | h | h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    rw [h.1] at proper lift geometric subgroup <;>
    rw [h.2] at geometric <;> omega

/-- With positive retained rank, the only numerical possibilities
above rank three have five or six retained slots and retained rank one. -/
theorem positive_rank_remainder (mask : Mask) {r retained s : ℕ}
    (positive : 0 < cycleOverlap mask) (proper : (readings mask).length < 9)
    (high : 4 ≤ r) (active : 0 < retained)
    (lift : r ≤ retained + (9 - (readings mask).length))
    (geometric : (readings mask).length + 1 ≤ s + cycleOverlap mask)
    (subgroup : s + retained ≤ (readings mask).length) :
    retained = 1 ∧ ((readings mask).length = 5 ∨ (readings mask).length = 6) := by
  rcases mask_census.2.2.2.2.2.2.2.2 mask positive with
    h | h | h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    rw [h.1] at proper lift geometric subgroup ⊢ <;>
    rw [h.2] at geometric <;>
    omega

/-- At a positive abscissa on a real split twist, the two nontrivial
flex translations have opposite abscissa signs. The expressions for
the translated abscissae are given by the two secants to the flexes. -/
theorem flex_translate_x_product {F : Type*} [Field F] {s x y : F}
    (hx : x ≠ 0) (curve : y^2 = x^3+s^2) :
    (((y-s)/x)^2-x)*(((y+s)/x)^2-x) = -(4*s^2)/x := by
  have first : ((y-s)/x)^2-x = 2*s*(s-y)/x^2 := by
    field_simp [hx]
    linear_combination curve
  have second : ((y+s)/x)^2-x = 2*s*(s+y)/x^2 := by
    field_simp [hx]
    linear_combination curve
  rw [first, second]
  field_simp [hx]
  linear_combination -4*s^2*curve

theorem no_positive_flex_triple {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {s x y : F} (hx : 0 < x)
    (curve : y^2 = x^3+s^2) :
    ¬ (0 < ((y-s)/x)^2-x ∧ 0 < ((y+s)/x)^2-x) := by
  rintro ⟨first, second⟩
  have prod := mul_pos first second
  rw [flex_translate_x_product hx.ne' curve] at prod
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (sq_nonneg s))) hx.le)) prod

#print axioms mask_census
#print axioms index_criterion
#print axioms full_rank_limit
#print axioms positive_rank_remainder
#print axioms flex_translate_x_product
#print axioms no_positive_flex_triple

end OMA.SemiMagicCubes.WholeSquareHeronProjectionThreshold
