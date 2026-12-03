import WitnessCommonProductFibre

/-! Exact exits from the quotient orbits and the shared physical fibre. -/

namespace OMA.WitnessCommonProduct

open OMA.WitnessCubeClassJoin (Point pairLess cubeRat)

def originalRatios (l : Level) : List ℚ :=
  (1 :: (marks l).map (fun p => p.1/p.2)).eraseDups

def exactRatios (l : Level) : Bool :=
  let observed := ratios l
  let allowed := originalRatios l
  observed.all allowed.contains && allowed.all observed.contains

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check97 : exactRatios level97 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checkLocal : exactRatios localLevel = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checkPerimeter : exactRatios perimeter = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checkMoved : exactRatios moved = true := by decide +kernel

theorem ranges {l : Level} (hl : l ∈ levels) {X : ℚ} : X ∈ ratios l ↔ X ∈ originalRatios l := by
  have check : exactRatios l = true := by
    simp [levels] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact check97
    · exact checkLocal
    · exact checkPerimeter
    · exact checkMoved
  have e := Bool.and_eq_true_iff.mp check
  constructor
  · intro hx
    simpa using List.all_eq_true.mp e.1 X hx
  · intro hx
    simpa using List.all_eq_true.mp e.2 X hx

def decodedOriginal (l : Level) : List Point :=
  ((originalRatios l).flatMap (decode (Q l))).eraseDups

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem decode_checked : levels.all (fun l =>
    (decodedOriginal l).all (known l).contains &&
    (known l).all (decodedOriginal l).contains) = true := by decide +kernel

theorem no_extra {l : Level} (hl : l ∈ levels) {a : Point} :
    a ∈ factors l ↔ a ∈ known l := by
  have h : a ∈ factors l ↔ a ∈ decodedOriginal l := by
    simp only [factors,decodedOriginal,List.mem_eraseDups,List.mem_flatMap,ranges hl]
  rw [h]
  have e := Bool.and_eq_true_iff.mp (List.all_eq_true.mp decode_checked l hl)
  constructor
  · intro ht
    simpa using List.all_eq_true.mp e.1 a ht
  · intro ht
    simpa using List.all_eq_true.mp e.2 a ht

def probed (s : Interior) : Bool :=
  geometry s && (probes s).all fun t =>
    (radicands s t).all (fun r => decide (0 < r)) &&
      (decide (((radicands s t).filter cubeRat).length=1) && fails s t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem probes_checked : levels.all (fun l => (physicalShapes l).all probed) = true := by
  decide +kernel

theorem no_physical_lift {l : Level} (hl : l ∈ levels) {a b : Point}
    (ha : a ∈ factors l) (hb : b ∈ factors l) (ord : pairLess a b = true)
    {t : ℚ} (ht : t ∈ probes (fromFactors a b)) :
    ¬ ∀ z ∈ radicands (fromFactors a b) t, ∃ r : ℚ, 0 < r ∧ r^3=z := by
  have hs := shape_in_scope ((no_extra hl).mp ha) ((no_extra hl).mp hb) ord
  have checked := List.all_eq_true.mp (List.all_eq_true.mp probes_checked _ hl) _ hs
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 t ht
  exact failure_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2

end OMA.WitnessCommonProduct

#print axioms OMA.WitnessCommonProduct.check97
#print axioms OMA.WitnessCommonProduct.checkLocal
#print axioms OMA.WitnessCommonProduct.checkPerimeter
#print axioms OMA.WitnessCommonProduct.checkMoved
#print axioms OMA.WitnessCommonProduct.ranges
#print axioms OMA.WitnessCommonProduct.no_extra
#print axioms OMA.WitnessCommonProduct.probes_checked
#print axioms OMA.WitnessCommonProduct.no_physical_lift

