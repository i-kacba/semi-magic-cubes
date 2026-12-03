import WholeSquareArrangementMovingCensusSmall
import WholeSquareArrangementMovingCensusCoverage
import WholeSquareArrangementMovingCensusTailA
import WholeSquareArrangementMovingCensusTailB
import WholeSquareArrangementMovingCensusTailC
import WholeSquareArrangementMovingCensusProfiles
import WholeSquareArrangementMovingCensusCornerA
import WholeSquareArrangementMovingCensusCornerB
import WholeSquareArrangementMovingCensusCornerC
import WholeSquareArrangementMovingCubicExclusion

/-! Exact outputs of the connected rational direction census. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

open WholeSquareArrangementConics (Cell boxes)

private theorem checked_output {s : Schedule} (h : s ∈ schedules)
    (n119 : s.mask ≠ 119) (n127 : s.mask ≠ 127) (n255 : s.mask ≠ 255) (n239 : s.mask ≠ 239) : outputCheck s := by
  have this : ∃ k : Fin 8, schedules[k.val] = s := by
    obtain ⟨k,lt,he⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨k,lt⟩,he⟩
  obtain ⟨k,hk⟩ := this
  subst s
  fin_cases k
  · exact run0
  · exact run1
  · exact run2
  · exact (n119 rfl).elim
  · exact (n127 rfl).elim
  · exact run5
  · exact (n239 rfl).elim
  · exact (n255 rfl).elim

theorem connected_replay : ReplayOutputs where
  check := fun _ h n119 n127 n255 n239 => checked_output h n119 n127 n255 n239
  corner := by
    intro n h
    simp [mixedLabels] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact corner_2
    · exact corner_3
    · exact corner_4
    · exact corner_12
    · exact corner_7
    · exact corner_14
    · exact corner_6

  tail := by
    intro n h
    simp [mixedLabels] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tail_2
    · exact tail_3
    · exact tail_4
    · exact tail_12
    · exact tail_7
    · exact tail_14
    · exact tail_6

theorem schedule_outputs {s : Schedule} (h : s ∈ schedules)
    (n119 : s.mask ≠ 119) (n127 : s.mask ≠ 127) (n255 : s.mask ≠ 255) (n239 : s.mask ≠ 239) {p : List Ray} :
    p ∈ run records s ↔ p ∈ outputFor s.mask :=
  schedule_outputs_of_replay connected_replay h n119 n127 n255 n239

theorem connected_complete {m : ℕ} (hm : m ∈ connectedMasks)
    {u : Profile} {am : WholeSquareArrangementConics.Cell → ℚ}
    (an : ∀ i, am i ≠ 0) (rels : FourRelations u am) (shape : Shape m u)
    (ok : RespectsTests m u) :
    m=238 ∧ (List.ofFn u=firstProfile ∨ List.ofFn u=secondProfile) :=
  connected_complete_of_replay connected_replay hm an rels shape ok

private def witnessProfile (swap : Bool) : Profile :=
  fun i => (if swap then secondProfile else firstProfile).getD i.val .blank

private def witnessAmplitudes : Cell → ℚ := ![1,3,-2,3,2,-1,-2,-1,-3]

private theorem witness_shape (swap : Bool) : Shape 238 (witnessProfile swap) := by
  intro i
  cases swap <;> fin_cases i <;>
    first
    | exact ⟨1,1,by decide,rfl⟩
    | exact ⟨7,by decide,rfl⟩
    | exact ⟨14,by decide,rfl⟩

private theorem witness_tests (swap : Bool) : RespectsTests 238 (witnessProfile swap) := by
  apply List.all_eq_true.mp
  cases swap <;> decide +kernel

private theorem witness_relations (swap : Bool) :
    FourRelations (witnessProfile swap) witnessAmplitudes := by
  intro b hb
  let value (i : Cell) (k : Fin 4) :=
    (evalVec (coeff (witnessProfile swap i)) k : ℚ) * witnessAmplitudes i
  have h : boxes.all (fun e => decide (∀ k,
      value e.1 k + value e.2.2.2 k = value e.2.1 k + value e.2.2.1 k)) := by
    cases swap <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

/-- Both profiles occur with nonzero rational amplitudes in the coefficient
model. Positivity and base-point-freeness are additional geometric conditions. -/
theorem connected_profiles_iff {m : ℕ} (hm : m ∈ connectedMasks) {p : List Ray} :
    (∃ (u : Profile) (am : Cell → ℚ),
      List.ofFn u = p ∧ (∀ i, am i ≠ 0) ∧ FourRelations u am ∧
      Shape m u ∧ RespectsTests m u) ↔
    m = 238 ∧ (p = firstProfile ∨ p = secondProfile) := by
  constructor
  · rintro ⟨u,am,rfl,an,rels,shape,tests⟩
    exact connected_complete hm an rels shape tests
  · rintro ⟨rfl,rfl|rfl⟩
    · exact ⟨witnessProfile false,witnessAmplitudes,by decide,by decide,
        witness_relations false,witness_shape false,witness_tests false⟩
    · exact ⟨witnessProfile true,witnessAmplitudes,by decide,by decide,
        witness_relations true,witness_shape true,witness_tests true⟩

theorem connected_basepoint {m : ℕ} (hm : m ∈ connectedMasks)
    {u : Profile} {am : WholeSquareArrangementConics.Cell → ℚ}
    (an : ∀ i, am i ≠ 0) (rels : FourRelations u am) (shape : Shape m u)
    (ok : RespectsTests m u) : ∀ i, commonZero (u i) :=
  connected_basepoint_of_replay connected_replay hm an rels shape ok

open WholeSquareArrangementMovingCubicExclusion
  (DisconnectedTest remainingDisconnectedMasks normalized_cubic_excluded_of_replay)

/-- In the normalized marked chart, the complete rational census excludes
the connected masks. The disconnected geometric reductions are supplied by
their terminal coefficient tests. -/
theorem normalized_cubic_excluded {m : ℕ}
    (hm : m ∈ WholeSquareArrangementMovingCubics.mixedMaskReps)
    {u : Profile} {am : WholeSquareArrangementConics.Cell → ℚ}
    (an : ∀ i, am i ≠ 0) (rels : FourRelations u am) (shape : Shape m u)
    (tests : RespectsTests m u) (noBasepoint : ∃ i, commonZero (u i) = false)
    (disconnected : m ∈ remainingDisconnectedMasks → DisconnectedTest) : False :=
  normalized_cubic_excluded_of_replay connected_replay hm an rels shape tests noBasepoint disconnected

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

open OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
#print axioms root_bounds
#print axioms menu_complete
#print axioms run_complete
#print axioms records_checked
#print axioms OMA.SemiMagicCubes.WholeSquareArrangementMovingCubics.mixed_mask_coverage
#print axioms schedule_outputs
#print axioms connected_complete
#print axioms connected_profiles_iff
#print axioms connected_basepoint
#print axioms normalized_cubic_excluded
