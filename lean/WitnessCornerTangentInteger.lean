import WitnessCornerTangent

namespace OMA.WitnessCornerTangent

structure Homogeneous where
  mNum : ℤ
  mDen : ℤ
  cellDen : ℤ
  aNum : ℤ
  cNum : ℤ

def homogeneous (e f u v : ℤ) : Homogeneous :=
  let H := 2 * e * u - 3 * f * v
  let J := 8 * e * f * v ^ 3 + u * H ^ 2
  let md := 4 * f ^ 2 * v ^ 6
  let mn := md + u ^ 3 * J
  let L := 16 * f ^ 4 * v ^ 11
  let A := 12 * f ^ 2 * v ^ 5 * mn - 2 * f * v ^ 3 * u * H * mn - md * u ^ 2 * J
  let C := 3 * L + 8 * f ^ 3 * v ^ 9 * u * H - u ^ 2 * J * (mn + md)
  ⟨mn, md, L, A, C⟩

def Homogeneous.corner (z : Homogeneous) : ℤ :=
  let M := z.mNum
  let N := z.mDen
  let L := z.cellDen
  let A := z.aNum
  let C := z.cNum
  let D := 6 * L - C
  let scale := 2 * L * (M ^ 3 - N ^ 3)
  let row := N ^ 2 * (M * A ^ 2 - N * C ^ 2) - scale * C
  let col := scale * A - M * N * (M * A ^ 2 - N * D ^ 2)
  row ^ 3 + col ^ 3 - (scale * A) ^ 3

theorem homogeneous_inputs (e f u v : ℤ) (hf : f ≠ 0) (hv : v ≠ 0) :
    let B : ℚ := (e : ℚ) / f
    let q : ℚ := (u : ℚ) / v
    let z := homogeneous e f u v
    (z.mNum : ℚ) = (z.mDen : ℚ) * m B q ∧
      (z.aNum : ℚ) = (z.cellDen : ℚ) * a B q ∧
      (z.cNum : ℚ) = (z.cellDen : ℚ) * c B q := by
  have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv
  simp only [homogeneous, m, j, h, a, c]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> field_simp <;> ring

private theorem corner_scale {B q : ℚ} (z : Homogeneous)
    (hm : (z.mNum : ℚ) = (z.mDen : ℚ) * m B q)
    (ha : (z.aNum : ℚ) = (z.cellDen : ℚ) * a B q)
    (hc : (z.cNum : ℚ) = (z.cellDen : ℚ) * c B q) :
    (z.corner : ℚ) = ((z.cellDen : ℚ) ^ 2 * (z.mDen : ℚ) ^ 3 * q) ^ 3 * numerator B q := by
  have hD : 2 * (z.cellDen : ℚ) * ((z.mNum : ℚ)^3 - (z.mDen : ℚ)^3) =
      (z.cellDen : ℚ) * (z.mDen : ℚ)^3 * q^2 * w B q := by
    rw [hm, mul_pow, ← mul_sub_one]
    have hdelta : m B q ^ 3 - 1 = q ^ 3 * j B q * t B q := by simp only [m, t]; ring
    rw [hdelta]
    unfold w
    ring
  have hC : 6 * (z.cellDen : ℚ) - (z.cNum : ℚ) = (z.cellDen : ℚ) * d B q := by
    rw [hc]; unfold d; ring
  have hU : (z.mNum : ℚ) * (z.aNum : ℚ)^2 - (z.mDen : ℚ) * (z.cNum : ℚ)^2 =
      (z.mDen : ℚ) * (z.cellDen : ℚ)^2 * q * rowCore B q := by
    rw [hm, ha, hc]
    linear_combination (z.mDen : ℚ) * (z.cellDen : ℚ)^2 * (cores B q).1
  have hV : (z.mNum : ℚ) * (z.aNum : ℚ)^2 - (z.mDen : ℚ) * (6 * (z.cellDen : ℚ) - (z.cNum : ℚ))^2 =
      (z.mDen : ℚ) * (z.cellDen : ℚ)^2 * q * colCore B q := by
    rw [hm, ha, hC]
    linear_combination (z.mDen : ℚ) * (z.cellDen : ℚ)^2 * (cores B q).2
  simp only [Homogeneous.corner]
  push_cast
  rw [hD, hU, hV, hm, ha, hc]
  unfold numerator rowX colX
  ring

theorem homogeneous_scaling (e f u v : ℤ) (hf : f ≠ 0) (hv : v ≠ 0) :
    let B : ℚ := (e : ℚ) / f
    let q : ℚ := (u : ℚ) / v
    let z := homogeneous e f u v
    let S := (z.cellDen : ℚ)^2 * (z.mDen : ℚ)^3 * q
    (z.corner : ℚ) = S ^ 3 * numerator B q := by
  obtain ⟨hm, ha, hc⟩ := homogeneous_inputs e f u v hf hv
  exact corner_scale _ hm ha hc

end OMA.WitnessCornerTangent

#print axioms OMA.WitnessCornerTangent.homogeneous_inputs
#print axioms OMA.WitnessCornerTangent.homogeneous_scaling
