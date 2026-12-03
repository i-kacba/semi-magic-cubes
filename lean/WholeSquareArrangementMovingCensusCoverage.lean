import WholeSquareArrangementMovingCensusTail

/-! Transfer from the exact finite outputs to the rational coefficient model. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

open WholeSquareArrangementConics (Cell bit)

structure ReplayOutputs : Prop where
  check : ∀ s ∈ schedules, s.mask ≠ 119 → s.mask ≠ 127 → s.mask ≠ 255 → s.mask ≠ 239 → outputCheck s
  corner : CornerReplay
  tail : TailReplay

theorem schedule_outputs_of_replay (replay : ReplayOutputs) {s : Schedule} (h : s ∈ schedules)
    (n119 : s.mask ≠ 119) (n127 : s.mask ≠ 127) (n255 : s.mask ≠ 255) (n239 : s.mask ≠ 239) {p : List Ray} :
    p ∈ run records s ↔ p ∈ outputFor s.mask := by
  rcases Bool.or_eq_true_iff.mp (replay.check s h n119 n127 n255 n239) with e|e
  · rw [eq_of_beq e]
  · rw [eq_of_beq e,List.mem_reverse]

/-- Every connected tested coefficient array occurs in one of the two exact
profiles. The assumptions are about normalized directions and the four
linear coefficient equations, with arbitrary nonzero rational amplitudes. -/
theorem connected_complete_of_replay (replay : ReplayOutputs) {m : ℕ} (hm : m ∈ connectedMasks)
    {u : Profile} {am : Cell → ℚ} (an : ∀ i, am i ≠ 0) (rels : FourRelations u am)
    (shape : Shape m u) (ok : RespectsTests m u) :
    m=238 ∧ (List.ofFn u=firstProfile ∨ List.ofFn u=secondProfile) := by
  rw [← schedules_cover] at hm
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
  by_cases n119 : s.mask=119
  · exact (parallel_mask_excluded (Or.inl n119) shape ok).elim
  by_cases n127 : s.mask=127
  · exact (parallel_mask_excluded (Or.inr n127) shape ok).elim
  by_cases n255 : s.mask=255
  · rw [n255] at shape ok
    exact (single_corner_mask_excluded replay.corner an rels shape ok).elim
  by_cases n239 : s.mask=239
  · rw [n239] at shape ok
    exact (seven_mixed_mask_excluded replay.tail an rels shape ok).elim
  have support : ∀ q ∈ s.pureSteps, q ∈ allSteps ∧ bit s.mask q.1 = false := by
    intro q hq
    have h := List.all_eq_true.mp (List.all_eq_true.mp schedules_supported s hs) q hq
    simpa [Bool.and_eq_true,List.contains_iff_mem] using h
  have covered := run_complete records_checked s support an rels shape ok
  have mem : List.ofFn u ∈ outputFor s.mask := by
    rcases covered with err|entry
    · have h := (schedule_outputs_of_replay replay hs n119 n127 n255 n239).mp err
      by_cases eq : s.mask=238 <;> simp [outputFor,eq,firstProfile,secondProfile] at h
    · exact (schedule_outputs_of_replay replay hs n119 n127 n255 n239).mp entry
  by_cases e : s.mask=238
  · exact ⟨e,by simpa [outputFor,e] using mem⟩
  · simp [outputFor,e] at mem

def commonZero (r : Ray) : Bool := dot (-1,1,-1,1) (coeff r) == 0

theorem connected_basepoint_of_replay (replay : ReplayOutputs) {m : ℕ} (hm : m ∈ connectedMasks)
    {u : Profile} {am : Cell → ℚ} (an : ∀ i, am i ≠ 0) (rels : FourRelations u am)
    (shape : Shape m u) (ok : RespectsTests m u) :
    ∀ i, commonZero (u i) := by
  obtain ⟨_,h|h⟩ := connected_complete_of_replay replay hm an rels shape ok
  · intro i
    have mem : u i ∈ firstProfile := h ▸ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact List.all_eq_true.mp (by decide : firstProfile.all commonZero) _ mem
  · intro i
    have mem : u i ∈ secondProfile := h ▸ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact List.all_eq_true.mp (by decide : secondProfile.all commonZero) _ mem


end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

open OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
#print axioms root_bounds
#print axioms menu_complete
#print axioms run_complete
#print axioms records_checked
#print axioms connected_complete_of_replay
#print axioms connected_basepoint_of_replay
