import WitnessCornerSurfaceCertificate

/-! Arithmetic certificate for the four multiples of the crossing supplied by the
single-secant records, with the marked 2-torsion translate and both signs. -/

namespace OMA.WitnessCornerSurface

private def ratio : ℚ := 61 / 35
private def baseX : ℚ := -35 / 104
private def baseY : ℚ := 68 / 35
private def E4 : ℚ := 4 * ratio ^ 2 * liftA ratio
private def E2 : ℚ := liftB ratio

theorem seed_lift : baseY ^ 2 = liftValue ratio baseX := by
  norm_num [ratio, baseX, baseY, liftValue, liftA, liftB, k]

private def seed : ℚ × ℚ :=
  let U := 2 * ratio * (baseY + ratio) / baseX ^ 2
  (U, baseX * (U ^ 2 - E4) / (2 * ratio))

private def torsion : ℚ × ℚ := (-E2, 0)

private abbrev curve (P : ℚ × ℚ) : Prop := P.2 ^ 2 = (P.1 + E2) * (P.1 ^ 2 - E4)

theorem seed_curve : curve seed := by
  norm_num [curve, seed, ratio, baseX, baseY, E4, E2, liftA, liftB, k]

theorem torsion_curve : curve torsion := by simp [curve, torsion]

private def add (P Q : ℚ × ℚ) : Option (ℚ × ℚ) :=
  if P.1 = Q.1 ∧ P.2 = -Q.2 then none else
  let s := if P.1 = Q.1 then (3 * P.1 ^ 2 + 2 * E2 * P.1 - E4) / (2 * P.2)
    else (Q.2 - P.2) / (Q.1 - P.1)
  let U := s ^ 2 - E2 - P.1 - Q.1
  some (U, s * (P.1 - U) - P.2)

private def toLift (P : ℚ × ℚ) : ℚ × ℚ :=
  let x := 2 * ratio * P.2 / (P.1 ^ 2 - E4)
  (x, P.1 / (2 * ratio) * x ^ 2 - ratio)

private def orbit : List (ℚ × ℚ) :=
  let p1 := some seed
  let p2 := p1.bind (add seed)
  let p3 := p2.bind (add seed)
  let p4 := p3.bind (add seed)
  let multiples := [p1, p2, p3, p4]
  (multiples ++ multiples.map (fun p => p.bind (add torsion))).filterMap id

def seedLifts : List (ℚ × ℚ) := orbit.map toLift

private def checked (P : ℚ × ℚ) : Bool :=
  let (x, y) := toLift P
  decide (curve P ∧ P.1 ^ 2 ≠ E4 ∧ x ≠ 0) &&
    signs.all (fun sx => signs.all (fun sy => signs.all (fun row => signs.all (fun col =>
      rejected ratio (withSign x sx) (withSign y sy) row col))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem seed_orbit_checked : orbit.length = 8 ∧ orbit.all checked = true := by
  decide +kernel

theorem seed_orbit_excluded {x y : ℚ} (h : (x,y) ∈ seedLifts) (sx sy row col : Bool)
    (hpos : ∀ t ∈ eight ratio (withSign x sx) (withSign y sy) row col, 0 < t)
    (hdis : (eight ratio (withSign x sx) (withSign y sy) row col).Nodup) :
    ¬ ∃ Z : ℚ, corner ratio (withSign x sx) (withSign y sy) row col = Z ^ 3 := by
  obtain ⟨P, hP, hxy⟩ := List.mem_map.mp h
  have hC := List.all_eq_true.mp seed_orbit_checked.2 P hP
  simp only [checked, hxy, Bool.and_eq_true] at hC
  have hm (s : Bool) : s ∈ signs := by cases s <;> simp [signs]
  have hx := List.all_eq_true.mp hC.2 sx (hm sx)
  have hy := List.all_eq_true.mp hx sy (hm sy)
  have hr := List.all_eq_true.mp hy row (hm row)
  exact rejected_sound (List.all_eq_true.mp hr col (hm col)) hpos hdis

end OMA.WitnessCornerSurface

#print axioms OMA.WitnessCornerSurface.seed_lift
#print axioms OMA.WitnessCornerSurface.seed_curve
#print axioms OMA.WitnessCornerSurface.torsion_curve
#print axioms OMA.WitnessCornerSurface.seed_orbit_checked
#print axioms OMA.WitnessCornerSurface.seed_orbit_excluded
