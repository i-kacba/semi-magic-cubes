import WitnessScoreFibresBase

/-! Exact two-root joins to the complete R46 axes and transposed R48 axes. -/

namespace OMA.WitnessScoreFibres

open OMA.WitnessCubeClassJoin (Mark)
open OMA.WitnessReverseHole (Row strips)

abbrev Axis := ℚ × ℚ

def axis (x y z : ℚ) : Axis := (1-(x/y)^3,1-(x/z)^3)

def axisFromMark (m : Mark) : Option Axis := do
  let z ← m.z
  if 0 < m.x ∧ m.x < m.y ∧ m.y < z then some (axis m.x m.y z) else none

def axisFromRow (r : Row) : Option Axis :=
  match [r.1,r.2.1,r.2.2].insertionSort (· ≤ ·) with
  | [x,y,z] => if 0<x ∧ x<y ∧ y<z then some (axis x y z) else none
  | _ => none

def oldAxes : List Axis := OMA.WitnessCubeClassJoin.Certified.directArchive.filterMap axisFromMark
def newAxes : List Axis := strips.flatMap fun s =>
  (axisFromRow s.first).toList ++ (axisFromRow s.second).toList
def catalogueAxes : List Axis := oldAxes ++ newAxes

theorem old_axis_covered {m : Mark} (hm : m ∈ OMA.WitnessCubeClassJoin.archive)
    {a : Axis} (h : axisFromMark m=some a) : a ∈ catalogueAxes := by
  apply List.mem_append_left
  apply List.mem_filterMap.mpr
  exact ⟨m,OMA.WitnessCubeClassJoin.Certified.archive_direct ▸ hm,h⟩

theorem new_axis_covered {s : OMA.WitnessReverseHole.Strip} (hs : s ∈ strips) {a : Axis}
    (h : axisFromRow s.first=some a ∨ axisFromRow s.second=some a) : a ∈ catalogueAxes := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨s,hs,?_⟩
  rcases h with h | h <;> simp [h]

def targetRatios : List ℚ := (baseShapes.flatMap fun s => [s.k,s.M/s.L]).eraseDups

def rejectAxes (L : List Axis) : Bool :=
  let targets := targetRatios
  L.all fun a => !(targets.contains (a.2/a.1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem catalogue_checked : rejectAxes catalogueAxes=true := by decide +kernel

theorem no_catalogue_join {s : Shape} (hs : s ∈ baseShapes) {a : Axis} (ha : a ∈ catalogueAxes) :
    a.2/a.1 ≠ s.k ∧ a.2/a.1 ≠ s.M/s.L := by
  have e := List.all_eq_true.mp catalogue_checked _ ha
  have ht (x : ℚ) (hx : x ∈ [s.k,s.M/s.L]) : x ∈ targetRatios :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨s,hs,hx⟩)
  have hn : a.2/a.1 ∉ targetRatios := by simpa using e
  constructor <;> intro he <;> apply hn <;> rw [he] <;> exact ht _ (by simp)

theorem row_ratio {a : Axis} {s : Shape} {t : ℚ} (ht : t≠0)
    (h : a=(t,s.k*t)) : a.2/a.1=s.k := by rw [h]; exact mul_div_cancel_right₀ _ ht

theorem column_ratio {a : Axis} {s : Shape} {t : ℚ} (ht : t≠0) (hL : s.L≠0)
    (h : a=(s.L/t,s.M/t)) : a.2/a.1=s.M/s.L := by
  rw [h]
  dsimp only
  field_simp [ht,hL]

end OMA.WitnessScoreFibres

#print axioms OMA.WitnessScoreFibres.old_axis_covered
#print axioms OMA.WitnessScoreFibres.new_axis_covered
#print axioms OMA.WitnessScoreFibres.catalogue_checked
#print axioms OMA.WitnessScoreFibres.no_catalogue_join
#print axioms OMA.WitnessScoreFibres.row_ratio
#print axioms OMA.WitnessScoreFibres.column_ratio
