import WitnessCrossDifference

/-! Exact classification of the two known lifts in each R30 list. -/

namespace OMA.WitnessCrossDifference

open OMA.WitnessRankTwo (Point)
open OMA.WitnessCrossDiagonal (balanced total)
open OMA.WitnessCrossSections (Setup setupOK)

def Certificate (E : Setup) (counts : List ℕ) : Prop :=
  metrics E = counts ++ [2] ∧ (lifts E).toFinset = {firstPair E,secondPair E} ∧ setupOK E=true

instance (E : Setup) (counts : List ℕ) : Decidable (Certificate E counts) := by
  unfold Certificate
  infer_instance

theorem exactly_two_lifts {E : Setup} {counts : List ℕ} (h : Certificate E counts) {q : Point} :
    q ∈ lifts E ↔ q=firstPair E ∨ q=secondPair E := by
  rw [← List.mem_toFinset,h.2.1]
  simp

theorem first_forced {E : Setup} (he : setupOK E=true) :
    forced E (firstPair E) = E.cross.p^3 := by
  have hb := (OMA.WitnessCrossSections.setup_values he).1
  unfold balanced at hb
  simp [forced,firstPair,total] <;> linarith only [hb]

theorem second_forced {E : Setup} (he : setupOK E=true) :
    forced E (secondPair E) = E.x₀^3 := by
  simp only [setupOK,Bool.and_eq_true,decide_eq_true_eq] at he
  simp [forced,secondPair] <;> linarith only [he.2.1]

theorem classify_lifts {E : Setup} {counts : List ℕ} (h : Certificate E counts)
    {q : Point} {x : ℚ} (hq : q ∈ generated E) (hy : 0 < q.1) (hz : 0 < q.2)
    (hx : 0 < x) (hX : x^3=forced E q) :
    (q=firstPair E ∧ x=E.cross.p) ∨ (q=secondPair E ∧ x=E.x₀) := by
  have hinj := (Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)).injective
  rcases (exactly_two_lifts h).mp (mem_lifts_of_cube hq hy hz hx hX) with rfl | rfl
  · exact Or.inl ⟨rfl,hinj (hX.trans (first_forced h.2.2))⟩
  · exact Or.inr ⟨rfl,hinj (hX.trans (second_forced h.2.2))⟩

end OMA.WitnessCrossDifference

#print axioms OMA.WitnessCrossDifference.exactly_two_lifts
#print axioms OMA.WitnessCrossDifference.first_forced
#print axioms OMA.WitnessCrossDifference.second_forced
#print axioms OMA.WitnessCrossDifference.classify_lifts
