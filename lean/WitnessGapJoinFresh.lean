import WitnessGapJoinCertified

/-! The first additional seed beyond the archived cutoff and its cached joins. -/

namespace OMA.WitnessGapJoin

open OMA.WitnessTaxicabGraph (joined joined_swap)

def noTripleBlock (start : ℕ) : Prop :=
  (scope start).all (fun b => decide ((representations b).length<3))=true

instance (start : ℕ) : Decidable (noTripleBlock start) := by
  unfold noTripleBlock
  infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem freshBlock0 : noTripleBlock 2049 := by decide +kernel
theorem freshBlock1 : noTripleBlock 2081 := by decide +kernel
theorem freshBlock2 : noTripleBlock 2113 := by decide +kernel
theorem freshBlock3 : noTripleBlock 2145 := by decide +kernel
theorem freshBlock4 : noTripleBlock 2177 := by decide +kernel
theorem freshBlock5 : noTripleBlock 2209 := by decide +kernel

private theorem block_lt {start b : ℕ} (h : noTripleBlock start) (hm : b ∈ scope start) :
    (representations b).length<3 :=
  of_decide_eq_true (List.all_eq_true.mp h b hm)

theorem first_fresh {b : ℕ} (hl : 2049≤b) (hu : b<2241) : (representations b).length<3 := by
  have hr :
      (2049≤b ∧ b<2081) ∨ (2081≤b ∧ b<2113) ∨ (2113≤b ∧ b<2145) ∨
      (2145≤b ∧ b<2177) ∨ (2177≤b ∧ b<2209) ∨ (2209≤b ∧ b<2241) := by omega
  rcases hr with h | h | h | h | h | h
  · exact block_lt freshBlock0 (mem_scope.mpr ⟨h.1,h.2,by omega⟩)
  · exact block_lt freshBlock1 (mem_scope.mpr ⟨h.1,h.2,by omega⟩)
  · exact block_lt freshBlock2 (mem_scope.mpr ⟨h.1,h.2,by omega⟩)
  · exact block_lt freshBlock3 (mem_scope.mpr ⟨h.1,h.2,by omega⟩)
  · exact block_lt freshBlock4 (mem_scope.mpr ⟨h.1,h.2,by omega⟩)
  · exact block_lt freshBlock5 (mem_scope.mpr ⟨h.1,h.2,by omega⟩)

theorem fresh_roster :
    gap 2241=15072967 ∧ representations 2241=[(188,279),(225,298),(2241,2242)] := by
  decide +kernel

def freshQueries : List Mark := (List.sublistsLen 3 (representations 2241)).flatMap marks

private theorem fresh_mark {T : List Roots} {a z : Roots} (ht : List.Sublist T (representations 2241))
    (hlen : T.length=3) (hm : List.Sublist [a,z] T) : (a,z) ∈ freshQueries :=
  List.mem_flatMap.mpr ⟨T,List.mem_sublistsLen.mpr ⟨ht,hlen⟩,marks_complete hm⟩

theorem fresh_checks : freshQueries.length=3 ∧
    freshQueries.all (fun m => ((pairs catalog).all (fun n => decide (ratio n≠ratio m)))
      && archivedAbsent (ratio m))=true := by
  decide +kernel

theorem fresh_no_pair {c : ℕ} {T : List Roots} {a z x y : Roots}
    (hc : InScope c) (ht : List.Sublist T (representations 2241)) (hlen : T.length=3)
    (hm : List.Sublist [a,z] T) (hn : List.Sublist [x,y] (representations c)) :
    ratio (x,y)≠ratio (a,z) := by
  have hc' : 2≤(representations c).length := hn.length_le
  have hp := pairs_complete (catalog_complete hc (by omega)) hn
  have h := List.all_eq_true.mp fresh_checks.2 (a,z) (fresh_mark ht hlen hm)
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1 (x,y) hp)

theorem fresh_no_taxicab {T : List Roots} {a z : Roots}
    (ht : List.Sublist T (representations 2241)) (hlen : T.length=3)
    (hm : List.Sublist [a,z] T) (v : ℚ) : ¬ joined v (ratio (a,z)) := by
  intro hj
  have h := List.all_eq_true.mp fresh_checks.2 (a,z) (fresh_mark ht hlen hm)
  simp only [Bool.and_eq_true] at h
  exact absent_no_join h.2 (joined_swap hj)

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.freshBlock0
#print axioms OMA.WitnessGapJoin.freshBlock1
#print axioms OMA.WitnessGapJoin.freshBlock2
#print axioms OMA.WitnessGapJoin.freshBlock3
#print axioms OMA.WitnessGapJoin.freshBlock4
#print axioms OMA.WitnessGapJoin.freshBlock5
#print axioms OMA.WitnessGapJoin.first_fresh
#print axioms OMA.WitnessGapJoin.fresh_roster
#print axioms OMA.WitnessGapJoin.fresh_checks
#print axioms OMA.WitnessGapJoin.fresh_no_pair
#print axioms OMA.WitnessGapJoin.fresh_no_taxicab
