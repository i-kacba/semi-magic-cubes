import WitnessDoubleArmChecks0
import WitnessDoubleArmChecks1

/-! Exact replay over the eligible R47 anchor placements. -/

namespace OMA.WitnessDoubleArm

open OMA.WitnessCubeClassJoin (Point)

theorem checked : checks.all id=true := by
  rw [← List.take_append_drop 5 checks, List.all_append, checked0, checked1] <;> rfl

theorem chart_checked {r : Chart} (hr : r ∈ charts) : rejected r=true := by
  obtain ⟨hheight,s,hs,k,hk,e⟩ := chart_scope.mp hr
  obtain ⟨g,hg,hsg⟩ := List.mem_flatMap.mp hs
  have hr' : r ∈ chartsFrom (OMA.WitnessReverseHole.stripsFrom g) := by
    simp only [chartsFrom,List.mem_eraseDups,List.mem_filter,List.mem_flatMap,List.mem_map]
    exact ⟨⟨s,hsg,k,hk,e⟩,hheight⟩
  have hm : (chartsFrom (OMA.WitnessReverseHole.stripsFrom g)).all rejected ∈ checks :=
    List.mem_map.mpr ⟨g,hg,rfl⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp checked _ hm) _ hr'

theorem no_completion {r : Chart} (hr : r ∈ charts) {p q : Point}
    (hp : p ∈ bottom r) (hq : q ∈ right r) (he : eligible r p q = true) :
    ¬ ∃ z : ℚ, z^3 = ninth r p q := by
  have hc := chart_checked hr
  exact reject_sound hc hp hq he

theorem height_lower_of_scale {a b k : ℚ} {u v : ℕ} (hu : 0 < u)
    (ha : k*a=u) (hb : k*b=v) : (b/a).den ≤ u := by
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have ha' : a ≠ 0 := by
    intro e
    exact hu' (by simpa [e] using ha.symm)
  have he : b/a=(v:ℚ)/u := by
    apply (eq_div_iff hu').mpr
    rw [←ha]
    calc
      b / a * (k*a) = k*b := by field_simp [ha'] <;> ring
      _ = v := hb
  have dvd : ((b/a).den : ℤ) ∣ (u : ℤ) := by
    rw [he]
    simpa [Rat.divInt_eq_div] using Rat.den_dvd (v : ℤ) (u : ℤ)
  exact Nat.le_of_dvd hu (by exact_mod_cast dvd)

theorem not_old_height {r : Chart} (hr : r ∈ charts) {a b e : ℕ} {u : ℚ}
    (ha : 0 < a) (ea : u*r.a=a) (eb : u*r.b=b) (ee : u*r.e=e) :
    23779889 < a := by
  have h := (chart_scope.mp hr).1
  unfold outsideOldHeight at h
  have hcut : (23779889 : ℕ) < max (r.b/r.a).den (r.e/r.a).den := of_decide_eq_true h
  exact hcut.trans_le
    (max_le (height_lower_of_scale ha ea eb) (height_lower_of_scale ha ea ee))

def squareValues (r : Chart) (p q : Point) : Fin 3 → Fin 3 → ℚ :=
  ![![q.1^3,r.b^3,p.2^3],![r.a^3,ninth r p q,r.e^3],![p.1^3,r.d^3,q.2^3]]

def sumValue (r : Chart) (p q : Point) : ℚ := r.b^3+r.d^3+ninth r p q

theorem six_sums {r : Chart} {p q : Point}
    (hr : r.a^3+r.e^3=r.b^3+r.d^3)
    (hp : p.1^3-p.2^3=r.b^3-r.a^3)
    (hq : q.1^3-q.2^3=r.d^3-r.a^3) :
    (∀ i, ∑ j, squareValues r p q i j = sumValue r p q) ∧
    (∀ j, ∑ i, squareValues r p q i j = sumValue r p q) := by
  constructor <;> intro i <;> fin_cases i <;>
    simp [Fin.sum_univ_three,squareValues,sumValue,ninth] <;>
    first | ring1 | linear_combination hp | linear_combination hq |
      linear_combination hr | linear_combination hp+hq

end OMA.WitnessDoubleArm

#print axioms OMA.WitnessDoubleArm.checked
#print axioms OMA.WitnessDoubleArm.chart_checked
#print axioms OMA.WitnessDoubleArm.no_completion
#print axioms OMA.WitnessDoubleArm.not_old_height
#print axioms OMA.WitnessDoubleArm.six_sums

