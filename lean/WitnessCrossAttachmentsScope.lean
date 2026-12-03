import WitnessCrossAttachments

/-! Certificate interface for one screened pair of expanded sections. -/

namespace OMA.WitnessCrossAttachments

open OMA.WitnessRankTwo (Point)
open OMA.WitnessVaryingTrades (Grid)
open OMA.WitnessCrossSections (setup)

def Certificate (g : Grid) (i : Fin 4) (counts : List ℕ) : Prop :=
  let E := setup g i
  metrics g E = counts ++ [0] ∧ seedsOK g E = true ∧
    attachmentCoverage g E.cross.c ∧ attachmentCoverage g E.cross.a

instance (g : Grid) (i : Fin 4) (counts : List ℕ) : Decidable (Certificate g i counts) := by
  unfold Certificate
  infer_instance

theorem screen_empty {g : Grid} {i : Fin 4} {counts : List ℕ} (h : Certificate g i counts) :
    let E := setup g i
    screen (eligible E (left g E)) (eligible E (right g E)) = [] := by
  let E := setup g i
  have hr := congrArg List.reverse h.1
  rw [List.reverse_append] at hr
  have hh := congrArg List.head? hr
  have hz : (screen (eligible E (left g E)) (eligible E (right g E))).length = 0 := by
    simpa [metrics,E] using hh
  exact List.length_eq_zero_iff.mp hz

theorem no_equal_of_certificate {g : Grid} {i : Fin 4} {counts : List ℕ}
    (h : Certificate g i counts) {P Q : Point}
    (hL : P ∈ eligible (setup g i) (left g (setup g i)))
    (hR : Q ∈ eligible (setup g i) (right g (setup g i))) : P.1 ≠ Q.1 := by
  intro he
  have hmem := shared_coordinate_screened hL hR he
  rw [screen_empty h] at hmem
  simp at hmem

end OMA.WitnessCrossAttachments

#print axioms OMA.WitnessCrossAttachments.screen_empty
#print axioms OMA.WitnessCrossAttachments.no_equal_of_certificate
