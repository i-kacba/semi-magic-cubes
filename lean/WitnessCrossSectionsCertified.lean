import WitnessCrossSectionsFresh0
import WitnessCrossSectionsFresh1
import WitnessCrossSectionsFresh2
import WitnessCrossSectionsFresh3
import WitnessCrossSectionsP1930
import WitnessCrossSectionsP1931
import WitnessCrossSectionsP1932
import WitnessCrossSectionsP1933
import WitnessCrossSectionsR120
import WitnessCrossSectionsR121
import WitnessCrossSectionsR122
import WitnessCrossSectionsR123

/-! Complete exclusion for the two-representation sections on the R24 controls. -/

namespace OMA.WitnessCrossSections

open OMA.WitnessVaryingTrades (Grid)
open OMA.WitnessCrossDiagonal (inputs total scaledCube_of_cube positive_rest)

theorem checked_at {g : Grid} (hg : g ∈ inputs) (i : Fin 4) :
    ∃ n, Certificate (setup g i) n := by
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

theorem only_seed_matches {g : Grid} (hg : g ∈ inputs) (i : Fin 4) {M : Match} :
    M ∈ matchedPoints (setup g i) ↔ M = trivial (setup g i) ∨ M = old (setup g i) := by
  obtain ⟨_,hc⟩ := checked_at hg i
  exact matched_exactly hc

theorem no_open_diagonal_cube {g : Grid} (hg : g ∈ inputs) (i : Fin 4)
    {M : Match} (hm : M ∈ opened (setup g i)) : ¬ ∃ t : ℚ, t^3=diagonal (setup g i) M := by
  obtain ⟨_,hc⟩ := checked_at hg i
  have hM : M=old (setup g i) := by
    simpa only [hc.2.2.1,List.mem_singleton] using hm
  rintro ⟨t,ht⟩
  have htest : testDiagonal (setup g i) M = true := scaledCube_of_cube ht.symm
  rw [hM,hc.2.2.2.1] at htest
  contradiction

theorem old_control_verified {g : Grid} (hg : g ∈ inputs) (i : Fin 4) :
    let E := setup g i
    let M := old E
    (∀ x ∈ eight E M, 0<x) ∧ (eight E M).Nodup ∧ 0<diagonal E M ∧
      sixSums E M ∧ (¬ ∃ t : ℚ, t^3=diagonal E M) := by
  obtain ⟨_,hc⟩ := checked_at hg i
  let E := setup g i
  have hm : old E ∈ opened E := by
    change old (setup g i) ∈ opened (setup g i)
    rw [hc.2.2.1]
    simp
  have hset : setupOK E=true := hc.2.2.2.2
  obtain ⟨hp,hd,hdiag⟩ := opened_positive hset hm
  have hmatch := (List.mem_filter.mp hm).1
  exact ⟨hp,hd,hdiag,(matching_sums hset hmatch).1,no_open_diagonal_cube hg i hm⟩

theorem no_complete {g : Grid} (hg : g ∈ inputs) (i : Fin 4) {x y z t : ℚ}
    (hL : (x,y) ∈ left (setup g i)) (hR : (x,z) ∈ right (setup g i))
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (hd : (eight (setup g i) ((x,y),(x,z)) ++ [t]).Nodup)
    (hT : t^3=diagonal (setup g i) ((x,y),(x,z))) : False := by
  let E := setup g i
  let M : Match := ((x,y),(x,z))
  have hmem : M ∈ matchedPoints E := mem_matches.mpr ⟨hL,hR,⟨hx,hy⟩,⟨hx,hz⟩,rfl⟩
  have h8 : (eight E M).Nodup := (List.nodup_append.mp hd).1
  have hpos : 0 < diagonal E M := by rw [← hT]; exact pow_pos ht _
  have hraw := positive_rest (S := total E.cross) (p := (E.cross.d,z)) hpos
  have hopen : isOpen E M=true := by simp [isOpen,positiveDiagonal,M,h8,hraw]
  exact no_open_diagonal_cube hg i (List.mem_filter.mpr ⟨hmem,hopen⟩) ⟨t,hT⟩

end OMA.WitnessCrossSections

#print axioms OMA.WitnessCrossSections.checked_at
#print axioms OMA.WitnessCrossSections.only_seed_matches
#print axioms OMA.WitnessCrossSections.no_open_diagonal_cube
#print axioms OMA.WitnessCrossSections.old_control_verified
#print axioms OMA.WitnessCrossSections.no_complete
