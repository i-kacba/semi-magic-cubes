import WitnessCrossAttachmentsFresh0
import WitnessCrossAttachmentsFresh1
import WitnessCrossAttachmentsFresh2
import WitnessCrossAttachmentsFresh3
import WitnessCrossAttachmentsP1930
import WitnessCrossAttachmentsP1931
import WitnessCrossAttachmentsP1932
import WitnessCrossAttachmentsP1933
import WitnessCrossAttachmentsR120
import WitnessCrossAttachmentsR121
import WitnessCrossAttachmentsR122
import WitnessCrossAttachmentsR123

/-! Complete screening at every crossed placement of the three retained controls. -/

namespace OMA.WitnessCrossAttachments

open OMA.WitnessRankTwo (Point)
open OMA.WitnessVaryingTrades (Grid)
open OMA.WitnessCrossSections (setup)
open OMA.WitnessCrossDiagonal (inputs)

theorem checked_at {g : Grid} (hg : g ∈ inputs) (i : Fin 4) :
    ∃ counts, Certificate g i counts := by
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

theorem covers_both_anchors {g : Grid} (hg : g ∈ inputs) (i : Fin 4) :
    attachmentCoverage g (setup g i).cross.c ∧ attachmentCoverage g (setup g i).cross.a := by
  obtain ⟨_,hc⟩ := checked_at hg i
  exact hc.2.2

theorem no_fresh_coordinate {g : Grid} (hg : g ∈ inputs) (i : Fin 4) {P Q : Point}
    (hL : P ∈ eligible (setup g i) (left g (setup g i)))
    (hR : Q ∈ eligible (setup g i) (right g (setup g i))) : P.1 ≠ Q.1 := by
  obtain ⟨_,hc⟩ := checked_at hg i
  exact no_equal_of_certificate hc hL hR

theorem only_old_coordinates {g : Grid} (hg : g ∈ inputs) (i : Fin 4) {P Q : Point}
    (hL : P ∈ left g (setup g i)) (hR : Q ∈ right g (setup g i))
    (hp : 0 < P.1 ∧ 0 < P.2) (hq : 0 < Q.1 ∧ 0 < Q.2) (he : P.1=Q.1) :
    P.1=(setup g i).cross.p ∨ P.1=(setup g i).x₀ := by
  by_contra hn
  push_neg at hn
  have hl := mem_eligible.mpr ⟨hL,hp.1,hp.2,hn.1,hn.2⟩
  have hr := mem_eligible.mpr ⟨hR,hq.1,hq.2,he ▸ hn.1,he ▸ hn.2⟩
  exact no_fresh_coordinate hg i hl hr he

end OMA.WitnessCrossAttachments

#print axioms OMA.WitnessCrossAttachments.checked_at
#print axioms OMA.WitnessCrossAttachments.covers_both_anchors
#print axioms OMA.WitnessCrossAttachments.no_fresh_coordinate
#print axioms OMA.WitnessCrossAttachments.only_old_coordinates
