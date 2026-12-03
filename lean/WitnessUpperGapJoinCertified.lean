import WitnessUpperGapJoin

/-! Complete classification of the three upper-row placements in R33. -/

namespace OMA.WitnessUpperGapJoin

open OMA.WitnessGapJoin (Roots Mark Roster representations pairs triples queries archivedAbsent absent_no_join)
open OMA.WitnessTaxicabGraph (joined joined_swap)

def checkMark (m : Mark) : Bool :=
  decide (matching false true m=[] ∧ matching true false m=[] ∧ matching true true m=[m])
    && archivedAbsent (ratioAt true m)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem upper_joins :
    input.length=53 ∧ (triples input).length=4 ∧ (queries input).length=12 ∧
      (queries input).all checkMark=true := by
  decide +kernel

theorem only_upper_self {p q : Bool} {m n : Mark}
    (hs : p=true ∨ q=true) (hm : m ∈ queries input) (hn : n ∈ matching p q m) :
    p=true ∧ q=true ∧ n=m := by
  have hc := List.all_eq_true.mp upper_joins.2.2.2 m hm
  simp only [checkMark,Bool.and_eq_true,decide_eq_true_eq] at hc
  cases p <;> cases q
  · simp at hs
  · rw [hc.1.1] at hn
    simp at hn
  · rw [hc.1.2.1] at hn
    simp at hn
  · rw [hc.1.2.2] at hn
    exact ⟨rfl,rfl,by simpa using hn⟩

theorem matched_scope {b c : ℕ} {p q : Bool} {T : List Roots} {a z x y : Roots}
    (hb : InScope b) (hc : InScope c) (hs : p=true ∨ q=true)
    (ht : List.Sublist T (representations b)) (hlen : T.length=3)
    (hm : List.Sublist [a,z] T) (hn : List.Sublist [x,y] (representations c))
    (he : ratioAt q (x,y)=ratioAt p (a,z)) :
    p=true ∧ q=true ∧ (x,y)=(a,z) :=
  only_upper_self hs (primary_complete hb ht hlen hm)
    (matching_exact.mpr ⟨secondary_complete hc hn,he⟩)

theorem no_upper_archive {b : ℕ} {T : List Roots} {a z : Roots} (hb : InScope b)
    (ht : List.Sublist T (representations b)) (hlen : T.length=3)
    (hm : List.Sublist [a,z] T) (v : ℚ) : ¬ joined v (ratioAt true (a,z)) := by
  intro hj
  have hc := List.all_eq_true.mp upper_joins.2.2.2 (a,z) (primary_complete hb ht hlen hm)
  simp only [checkMark,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact absent_no_join hc.2 (joined_swap hj)

end OMA.WitnessUpperGapJoin

#print axioms OMA.WitnessUpperGapJoin.upper_joins
#print axioms OMA.WitnessUpperGapJoin.only_upper_self
#print axioms OMA.WitnessUpperGapJoin.matched_scope
#print axioms OMA.WitnessUpperGapJoin.no_upper_archive
