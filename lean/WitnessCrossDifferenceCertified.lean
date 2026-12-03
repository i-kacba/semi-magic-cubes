import WitnessCrossDifferenceFresh0
import WitnessCrossDifferenceFresh1
import WitnessCrossDifferenceFresh2
import WitnessCrossDifferenceFresh3
import WitnessCrossDifferenceP1930
import WitnessCrossDifferenceP1931
import WitnessCrossDifferenceP1932
import WitnessCrossDifferenceP1933
import WitnessCrossDifferenceR120
import WitnessCrossDifferenceR121
import WitnessCrossDifferenceR122
import WitnessCrossDifferenceR123

/-! Complete R30 coverage for every R28 placement of the three retained controls. -/

namespace OMA.WitnessCrossDifference

open OMA.WitnessRankTwo (Point)
open OMA.WitnessVaryingTrades (Grid)
open OMA.WitnessCrossSections (setup old eight diagonal sixSums old_control_verified)
open OMA.WitnessCrossDiagonal (inputs fixedRoots)

theorem checked_at {g : Grid} (hg : g ∈ inputs) (i : Fin 4) :
    ∃ counts, Certificate (setup g i) counts := by
  simp [inputs] at hg
  rcases hg with rfl | rfl | rfl
  · fin_cases i
    · exact ⟨_,fresh0_checked⟩
    · exact ⟨_,fresh1_checked⟩
    · exact ⟨_,fresh2_checked⟩
    · exact ⟨_,fresh3_checked⟩
  · fin_cases i
    · exact ⟨_,p1930_checked⟩
    · exact ⟨_,p1931_checked⟩
    · exact ⟨_,p1932_checked⟩
    · exact ⟨_,p1933_checked⟩
  · fin_cases i
    · exact ⟨_,r120_checked⟩
    · exact ⟨_,r121_checked⟩
    · exact ⟨_,r122_checked⟩
    · exact ⟨_,r123_checked⟩

theorem unique_open_lift {g : Grid} (hg : g ∈ inputs) (i : Fin 4) {q : Point} {x : ℚ}
    (hq : q ∈ generated (setup g i)) (hy : 0 < q.1) (hz : 0 < q.2) (hx : 0 < x)
    (hX : x^3=forced (setup g i) q)
    (hd : (eight (setup g i) ((x,q.1),(x,q.2))).Nodup) :
    ((x,q.1),(x,q.2))=old (setup g i) := by
  obtain ⟨_,hc⟩ := checked_at hg i
  rcases classify_lifts hc hq hy hz hx hX with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [eight,fixedRoots,firstPair] at hd
  · rfl

theorem old_recovered {g : Grid} (hg : g ∈ inputs) (i : Fin 4) :
    let E := setup g i
    secondPair E ∈ generated E ∧ E.x₀^3=forced E (secondPair E) ∧
      (∀ r ∈ eight E (old E), 0<r) ∧ (eight E (old E)).Nodup ∧
      0<diagonal E (old E) ∧ sixSums E (old E) ∧
      (¬ ∃ t : ℚ, t^3=diagonal E (old E)) := by
  obtain ⟨_,hc⟩ := checked_at hg i
  have hl := (exactly_two_lifts hc).mpr (Or.inr rfl)
  have hq := (List.mem_filter.mp hl).1
  exact ⟨hq,(second_forced hc.2.2).symm,old_control_verified hg i⟩

theorem no_complete {g : Grid} (hg : g ∈ inputs) (i : Fin 4) {q : Point} {x t : ℚ}
    (hq : q ∈ generated (setup g i)) (hy : 0 < q.1) (hz : 0 < q.2) (hx : 0 < x)
    (hX : x^3=forced (setup g i) q)
    (hd : (eight (setup g i) ((x,q.1),(x,q.2)) ++ [t]).Nodup)
    (ht : t^3=diagonal (setup g i) ((x,q.1),(x,q.2))) : False := by
  have hm := unique_open_lift hg i hq hy hz hx hX (List.nodup_append.mp hd).1
  rw [hm] at ht
  exact (old_control_verified hg i).2.2.2.2 ⟨t,ht⟩

end OMA.WitnessCrossDifference

#print axioms OMA.WitnessCrossDifference.checked_at
#print axioms OMA.WitnessCrossDifference.unique_open_lift
#print axioms OMA.WitnessCrossDifference.old_recovered
#print axioms OMA.WitnessCrossDifference.no_complete
