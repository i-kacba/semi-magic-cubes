import WitnessReverseHoleChecks0
import WitnessReverseHoleChecks1

/-! Complete bounded exclusion across all ten curves and 43 transposed strips. -/

namespace OMA.WitnessReverseHole

open OMA.WitnessCubeClassJoin (Mark archive keyOf)

theorem all_checked : checks.all id=true := by
  have e : checks.length=10 := by
    unfold checks
    rw [List.length_map]
    exact OMA.WitnessMixedDoubles.selected_marks.1
  have tail : (checks.drop 10).all id=true := by simp [← e]
  change (checks.drop 0).all id=true
  exact OMA.WitnessIndependentAxes.combine checked0 (
    OMA.WitnessIndependentAxes.combine checked1 (
    OMA.WitnessIndependentAxes.combine checked2 (
    OMA.WitnessIndependentAxes.combine checked3 (
    OMA.WitnessIndependentAxes.combine checked4 (
    OMA.WitnessIndependentAxes.combine checked5 (
    OMA.WitnessIndependentAxes.combine checked6 (
    OMA.WitnessIndependentAxes.combine checked7 (
    OMA.WitnessIndependentAxes.combine checked8 (
    OMA.WitnessIndependentAxes.combine checked9 (
      tail))))))))))

theorem strip_checked {s : Strip} (hs : s ∈ strips) : aligned s=true ∧ testStrip s=true := by
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp hs
  have hm : (stripsFrom g).all (fun s => aligned s && testStrip s) ∈ checks := by
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  have hh := List.all_eq_true.mp all_checked _ hm
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh _ h)

def shapeKey (r : Row) : ℚ × ℕ :=
  match [r.1,r.2.1,r.2.2].insertionSort (· ≤ ·) with
  | [x,y,z] =>
    let h := y^3-x^3
    ((z^3-x^3)/h,keyOf (integralGap h))
  | _ => (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem strip_count : strips.length=43 ∧ (strips.map (fun s => shapeKey s.first)).Nodup := by
  decide +kernel

theorem no_catalogue_shape {s : Strip} (hs : s ∈ strips) {c : Placement} (hc : c ∈ placements)
    {m : Mark} (hm : m ∈ archive) {z : ℕ} (hz : m.z=some z) {q : ℚ} (hq : 0<q)
    (hd : 0 < (attempt s c).gap) (hg : (m.gap:ℚ)*q^3=(attempt s c).gap) :
    (q*z)^3-(q*m.x)^3 ≠ (attempt s c).other := by
  intro he
  have e := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (strip_checked hs).2 c hc)).1
  have h := all_catalogue_offsets hm hd hq hg hz
  rw [he] at h
  simp [h] at e

theorem no_third_line {s : Strip} (hs : s ∈ strips) {c : Placement} (hc : c ∈ placements)
    {p : OMA.WitnessCubeClassJoin.Point} (hp : p ∈ candidates (attempt s c))
    (hx : 0<p.2) (hy : 0<p.1) (hf : 0<p.2^3+(attempt s c).other) :
    ¬ ∃ t : ℚ, t^3=p.2^3+(attempt s c).other := by
  exact forced_failure ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp (strip_checked hs).2 c hc)).2) hp hx hy hf

end OMA.WitnessReverseHole

#print axioms OMA.WitnessReverseHole.all_checked
#print axioms OMA.WitnessReverseHole.strip_count
#print axioms OMA.WitnessReverseHole.no_catalogue_shape
#print axioms OMA.WitnessReverseHole.no_third_line
