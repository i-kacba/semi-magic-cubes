import WitnessCrossSections

/-! Finite certificate data and recovery of the original eight-root placements. -/

namespace OMA.WitnessCrossSections

open OMA.WitnessVaryingTrades (Grid roots corner allCandidates_sums)
open OMA.WitnessCrossDiagonal (fixedRoots inputs inputs_mem)

def Certificate (E : Setup) (npos : ℕ) : Prop :=
  metrics E = [20,20,npos,npos,2,1] ∧
  (matchedPoints E).toFinset = {trivial E,old E} ∧
  opened E = [old E] ∧ testDiagonal E (old E)=false ∧ setupOK E=true

instance (E : Setup) (npos : ℕ) : Decidable (Certificate E npos) := by
  unfold Certificate
  infer_instance

theorem matched_exactly {E : Setup} {n : ℕ} (h : Certificate E n) {M : Match} :
    M ∈ matchedPoints E ↔ M = trivial E ∨ M = old E := by
  rw [← List.mem_toFinset,h.2.1]
  simp

theorem old_support (g : Grid) (i : Fin 4) :
    (eight (setup g i) (old (setup g i))).toFinset = (roots g).toFinset := by
  ext r
  fin_cases i <;> simp [eight,setup,old,fixedRoots,roots] <;> tauto

theorem old_diagonal {g : Grid} (hg : g ∈ inputs) (i : Fin 4) :
    diagonal (setup g i) (old (setup g i)) = corner g := by
  have hr := (allCandidates_sums (inputs_mem hg)).2.2.1
  unfold OMA.WitnessVaryingTrades.total at hr
  fin_cases i <;>
    simp [diagonal,setup,old,corner,OMA.WitnessCrossDiagonal.total,OMA.WitnessVaryingTrades.total] <;>
    linarith only [hr]

end OMA.WitnessCrossSections

#print axioms OMA.WitnessCrossSections.matched_exactly
#print axioms OMA.WitnessCrossSections.old_support
#print axioms OMA.WitnessCrossSections.old_diagonal
