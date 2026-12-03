import WholeSquareDetRatioRolle

/-! The two comparison Wronskians and the fully confluent determinant for
the cube-root pencil. -/
namespace OMA.SemiMagicCubes.WholeSquareDetRatio

open RootDeterminantUpper Set

theorem root_pos {s : ℝ} (hs : 0 < s) : 0 < Φ 0 s := by
  simpa only [Φ,P,Nat.cast_zero,sub_zero,one_mul] using
    (Real.rpow_pos_of_pos hs ((1 : ℝ)/3))

theorem root_cube {s : ℝ} (hs : 0 < s) : (Φ 0 s)^3=s := by
  simp only [Φ,P,Nat.cast_zero,sub_zero,one_mul]
  rw [← Real.rpow_natCast,← Real.rpow_mul hs.le]
  norm_num

theorem root_strict {s t : ℝ} (hs : 0 < s) (h : s < t) : Φ 0 s < Φ 0 t := by
  apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).lt_iff_lt.mp
  rw [root_cube hs,root_cube (hs.trans h)]
  exact h

private theorem phi_in_root {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Φ (k+1) s = P (k+1)*((Φ 0 s)^(3*k+2))⁻¹ := by
  change P (k+1)*s^((1 : ℝ)/3-((k+1 : ℕ) : ℝ)) = _
  congr 1
  conv_lhs => rw [← root_cube hs]
  exact cube_rpow (root_pos hs) k

private theorem phi_one {s : ℝ} (hs : 0 < s) : Φ 1 s = (1/3)*((Φ 0 s)^2)⁻¹ := by
  simpa only [P_values.1] using phi_in_root hs 0

private theorem phi_two {s : ℝ} (hs : 0 < s) : Φ 2 s = (-2/9)*((Φ 0 s)^5)⁻¹ := by
  simpa only [P_values.2.1] using phi_in_root hs 1

private theorem phi_three {s : ℝ} (hs : 0 < s) : Φ 3 s = (10/27)*((Φ 0 s)^8)⁻¹ := by
  simpa only [P_values.2.2.1] using phi_in_root hs 2

private theorem phi_four {s : ℝ} (hs : 0 < s) : Φ 4 s = (-80/81)*((Φ 0 s)^11)⁻¹ := by
  simpa only [P_values.2.2.2] using phi_in_root hs 3

theorem adjacent_comparison {s t w : ℝ} (hs : 0 < s) (hst : s < t) (htw : t < w) :
    Φ 0 t-Φ 0 s ≠ 0 ∧
    (Φ 0 t-Φ 0 s)*(Φ 1 w-Φ 1 t) -
      (Φ 1 t-Φ 1 s)*(Φ 0 w-Φ 0 t) ≠ 0 := by
  have ht := hs.trans hst
  have hw := ht.trans htw
  let a := Φ 0 s
  let b := Φ 0 t
  let c := Φ 0 w
  have ha : 0 < a := root_pos hs
  have hb : 0 < b := root_pos ht
  have hc : 0 < c := root_pos hw
  have ab : 0 < b-a := sub_pos.mpr (root_strict hs hst)
  have bc : 0 < c-b := sub_pos.mpr (root_strict ht htw)
  have ac : 0 < c-a := sub_pos.mpr (root_strict hs (hst.trans htw))
  refine ⟨ab.ne',?_⟩
  rw [phi_one hs,phi_one ht,phi_one hw]
  change (b-a)*((1/3)*(c^2)⁻¹-(1/3)*(b^2)⁻¹) -
    ((1/3)*(b^2)⁻¹-(1/3)*(a^2)⁻¹)*(c-b) ≠ 0
  have calcW : (b-a)*((1/3)*(c^2)⁻¹-(1/3)*(b^2)⁻¹) -
      ((1/3)*(b^2)⁻¹-(1/3)*(a^2)⁻¹)*(c-b) =
      (b-a)*(c-b)*(c-a)*(a*c+b*(a+c))/(3*a^2*b^2*c^2) := by
    field_simp [ha.ne',hb.ne',hc.ne']
    ring
  rw [calcW]
  exact (div_pos (mul_pos (mul_pos (mul_pos ab bc) ac) (by positivity)) (by positivity)).ne'

theorem derivative_comparison {s : ℝ} (hs : 0 < s) :
    Φ 1 s ≠ 0 ∧ Φ 1 s*Φ 3 s-(Φ 2 s)^2 ≠ 0 := by
  let z := Φ 0 s
  have hz : 0 < z := root_pos hs
  rw [phi_one hs,phi_two hs,phi_three hs]
  change (1/3)*(z^2)⁻¹ ≠ 0 ∧
    (1/3)*(z^2)⁻¹*((10/27)*(z^8)⁻¹)-((-2/9)*(z^5)⁻¹)^2 ≠ 0
  have W : (1/3)*(z^2)⁻¹*((10/27)*(z^8)⁻¹)-((-2/9)*(z^5)⁻¹)^2 = (2/27)/(z^10) := by
    field_simp [hz.ne']
    ring
  rw [W]
  exact ⟨(by positivity : 0 < (1/3 : ℝ)*(z^2)⁻¹).ne',
    (by positivity : 0 < (2/27 : ℝ)/(z^10)).ne'⟩

/-- At the final confluent zero, the shift is exactly nine fifths of
the positive cube root of the common argument. -/
theorem confluent_pencil {s : ℝ} (hs : 0 < s) (c : ℝ) :
    det3 (Φ 0 s-c) (Φ 1 s) (Φ 2 s) (Φ 1 s) (Φ 2 s) (Φ 3 s)
      (Φ 2 s) (Φ 3 s) (Φ 4 s)=(4/243)*(9*Φ 0 s-5*c)/(Φ 0 s)^16 := by
  let z := Φ 0 s
  have hz : 0 < z := root_pos hs
  rw [phi_one hs,phi_two hs,phi_three hs,phi_four hs]
  change det3 (z-c) ((1/3)*(z^2)⁻¹) ((-2/9)*(z^5)⁻¹)
    ((1/3)*(z^2)⁻¹) ((-2/9)*(z^5)⁻¹) ((10/27)*(z^8)⁻¹)
    ((-2/9)*(z^5)⁻¹) ((10/27)*(z^8)⁻¹) ((-80/81)*(z^11)⁻¹) =
      (4/243)*(9*z-5*c)/z^16
  unfold det3
  field_simp [hz.ne']
  ring

#print axioms adjacent_comparison
#print axioms derivative_comparison
#print axioms confluent_pencil

end OMA.SemiMagicCubes.WholeSquareDetRatio
