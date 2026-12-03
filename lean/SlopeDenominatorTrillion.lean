import SlopeDenominatorCompleteness
import SlopeDenominatorCertificate
import SlopeScaleRecognition

/-! Classification of reduced slope denominators through one trillion at the marked scale. -/

namespace OMA.SemiMagicCubes.SlopeDenominatorSieve

open RowSlopeSquare SlopeScaleRecognition

private theorem all_cases : ∀ t ∈ ExclusiveDiagonalSignature.seven,
    check bound (min t.1 t.2.1) (max t.1 t.2.1) t.2.2 = true := by
  intro t ht
  simp only [ExclusiveDiagonalSignature.seven,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case26
  · exact case8
  · exact case8
  · exact case182
  · exact case38
  · exact case4921
  · exact case65624

/-- Every row in the entire denominator interval has one of the marked slopes. -/
theorem small_den_iff {q : ℚ} (row : HasRow 152551 8727992 q 1) :
    q.den ≤ 1000000000000 ↔ q=1/8 ∨ q=31/182 := by
  constructor
  · intro h
    by_contra! ne
    exact h.not_gt (den_gt_of_checks all_cases row ne.1 ne.2)
  · rintro (rfl|rfl) <;> decide +kernel

theorem recognized_den_iff {H K q : ℚ} (kp : 0<K) (ratio : H/K=1147/65624)
    (hit : MeetsGrid H K) (row : HasRow H K q 1) :
    q.den ≤ 1000000000000 ↔ q=1/8 ∨ q=31/182 := by
  obtain ⟨c,hc,rfl,rfl⟩ := (grid_recognizes kp ratio).mp hit
  exact small_den_iff ((scale_row_iff hc).mp row)

#print axioms all_cases
#print axioms small_den_iff
#print axioms recognized_den_iff

end OMA.SemiMagicCubes.SlopeDenominatorSieve
