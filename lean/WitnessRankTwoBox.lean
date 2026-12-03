import WitnessRankTwoData

/-! Complete intersection certificate for the two coefficient boxes of radius twelve. -/

namespace OMA.WitnessRankTwo

def InBox (m n : ℤ) : Prop := -12 ≤ m ∧ m ≤ 12 ∧ -12 ≤ n ∧ n ≤ 12

theorem row_index {m : ℤ} (h₁ : -12 ≤ m) (h₂ : m ≤ 12) :
    ∃ i : Fin 25, (i.val:ℤ)-12=m := by
  refine ⟨⟨(m+12).toNat, by omega⟩, ?_⟩
  change ((m+12).toNat:ℤ)-12=m
  omega

def keysDisjoint : Bool :=
  (List.finRange 25).all fun i =>
    (leftRows i).all fun key =>
      (List.finRange 25).all fun j => !(rightRows j).contains key

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem keysDisjoint_ok : keysDisjoint = true := by decide +kernel

/-- Every common first coordinate from the two closed coefficient boxes is marked. -/
theorem shared_box12 {m n p q : ℤ} {e r h : ℚ} (hl : InBox m n) (hr : InBox p q)
    (left : orbitPair true m n = some (e,r)) (right : orbitPair false p q = some (e,h)) :
    e=675 ∨ e=678 := by
  by_contra he
  have he' : e ≠ 675 ∧ e ≠ 678 := ⟨fun h => he (Or.inl h), fun h => he (Or.inr h)⟩
  obtain ⟨i,hi⟩ := row_index hl.1 hl.2.1
  obtain ⟨j,hj⟩ := row_index hr.1 hr.2.1
  have il : signature e ∈ leftRows i := by
    rw [← leftRows_ok i, hi]
    exact row_mem hl.2.2.1 hl.2.2.2 left (Or.inr he')
  have ir : signature e ∈ rightRows j := by
    rw [← rightRows_ok j, hj]
    exact row_mem hr.2.2.1 hr.2.2.2 right (Or.inl rfl)
  have e0 := List.all_eq_true.mp keysDisjoint_ok i (by simp)
  have e1 := List.all_eq_true.mp e0 (signature e) il
  have e2 := List.all_eq_true.mp e1 j (by simp)
  simp [List.contains_iff_mem, ir] at e2

/-- Closure in the marked placement would require a repeated root or
the established rational noncube. -/
theorem no_complete_box12 {m n p q : ℤ} {e r h z : ℚ} (hl : InBox m n) (hr : InBox p q)
    (left : orbitPair true m n = some (e,r)) (right : orbitPair false p q = some (e,h))
    (h618 : e^3+r^3=curveSum true) (h619 : e^3+h^3=curveSum false)
    (hz : z^3=total-r^3-72^3) (hne : e ≠ 678) : False :=
  only_old_cube_completion (shared_box12 hl hr left right) h618 h619 hz hne

/-- Eliminating the shared root leaves a fixed cube difference. -/
theorem difference_reduction {e r h : ℚ} :
    (e^3+r^3=curveSum true ∧ e^3+h^3=curveSum false) ↔
      (r^3-h^3=(619:ℚ)^3-618^3 ∧ e^3=curveSum true-r^3) := by
  norm_num [curveSum,pivot,total]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith, by linarith⟩

theorem gap_seeds :
    (178:ℚ)^3-165^3=619^3-618^3 ∧ (115:ℚ)^3-72^3=619^3-618^3 := by
  norm_num

end OMA.WitnessRankTwo

#print axioms OMA.WitnessRankTwo.row_index
#print axioms OMA.WitnessRankTwo.keysDisjoint_ok
#print axioms OMA.WitnessRankTwo.shared_box12
#print axioms OMA.WitnessRankTwo.no_complete_box12
#print axioms OMA.WitnessRankTwo.difference_reduction
#print axioms OMA.WitnessRankTwo.gap_seeds
