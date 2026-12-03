import RootDeterminantUpper

/-! A common horizontal distortion bound for adjacent mixed differences of
the positive cube-root kernel. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedDistortion

open Set
open RootDeterminantUpper (Φ P P_values hasDerivAt_Φ)

private noncomputable def kernel (z : ℝ) : ℝ := -Φ 2 z

private theorem kernel_formula (z : ℝ) : kernel z = (2/9 : ℝ)*z^(-(5/3 : ℝ)) := by
  unfold kernel Φ
  rw [P_values.2.1]
  rw [show (1 : ℝ)/3-(↑(2 : ℕ) : ℝ) = -(5/3 : ℝ) by norm_num]
  ring

private theorem kernel_pos {z : ℝ} (hz : 0 < z) : 0 < kernel z := by
  rw [kernel_formula]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hz _)

private theorem kernel_comparison {a b x y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hx : a^3 ≤ x) (hxy : x ≤ y) (width : y-x ≤ b^3-a^3) :
    kernel y ≤ kernel x ∧ kernel x ≤ (b/a)^5*kernel y := by
  have xpos : 0 < x := (pow_pos ha 3).trans_le hx
  have ypos : 0 < y := xpos.trans_le hxy
  have expNonpos : -(5/3 : ℝ) ≤ 0 := by norm_num
  refine ⟨?_,?_⟩
  · rw [kernel_formula,kernel_formula]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos xpos hxy expNonpos) (by norm_num)
  let W := b/a
  have hW : 1 ≤ W := (le_div_iff₀ ha).2 (by simpa using hab)
  have wpos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have wCube : 1 ≤ W^3 := one_le_pow₀ hW
  have scale : W^3*a^3=b^3 := by
    rw [← mul_pow]
    dsimp [W]
    rw [div_mul_cancel₀ _ ha.ne']
  have diff : (W^3-1)*a^3 = b^3-a^3 := by linear_combination scale
  have bigger : y ≤ W^3*x := by
    have := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr wCube)
    nlinarith only [this,diff,width]
  have p := Real.rpow_le_rpow_of_nonpos ypos bigger expNonpos
  have shift : (W^3)^(-(5/3 : ℝ))=(W^5)⁻¹ := by
    rw [← Real.rpow_natCast W 3,← Real.rpow_mul wpos.le,
      show (↑(3 : ℕ) : ℝ)*(-(5/3 : ℝ)) = -(↑(5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg wpos.le,Real.rpow_natCast]
  rw [Real.mul_rpow (pow_nonneg wpos.le 3) xpos.le, shift] at p
  have hmul := mul_le_mul_of_nonneg_left p (pow_nonneg wpos.le 5)
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 5 wpos.ne'),one_mul] at hmul
  rw [kernel_formula,kernel_formula]
  change (2/9 : ℝ)*x^(-(5/3 : ℝ)) ≤ W^5*((2/9 : ℝ)*y^(-(5/3 : ℝ)))
  have scaled := mul_le_mul_of_nonneg_left hmul (show 0 ≤ (2/9 : ℝ) by norm_num)
  nlinarith only [scaled]

private noncomputable def band (l r s : ℝ) : ℝ := Φ 0 (s+l) - Φ 0 (s+r)
private noncomputable def bandDerivative (l r s : ℝ) : ℝ := Φ 1 (s+l) - Φ 1 (s+r)

/-- Change of a horizontal difference over one row band. -/
noncomputable def bandDiff (u v l r : ℝ) : ℝ :=
  Φ 0 (v+l) - Φ 0 (v+r) - (Φ 0 (u+l) - Φ 0 (u+r))

private theorem shifted_derivative (k : ℕ) {s l : ℝ} (hp : 0 < s+l) :
    HasDerivAt (fun z => Φ k (z+l)) (Φ (k+1) (s+l)) s := by
  exact HasDerivAt.comp_add_const s l (hasDerivAt_Φ k hp)

private theorem band_hasDerivAt {s l r : ℝ} (hl : 0 < s+l) (hr : 0 < s+r) :
    HasDerivAt (band l r) (bandDerivative l r s) s :=
  (shifted_derivative 0 hl).sub (shifted_derivative 0 hr)

private theorem bandDerivative_eq_kernel {s l r : ℝ} (hlr : l < r) (hl : 0 < s+l) :
    ∃ η ∈ Ioo l r, bandDerivative l r s = (r-l)*kernel (s+η) := by
  let f (z : ℝ) := -Φ 1 (s+z)
  have deriv (z : ℝ) (hz : z ∈ Icc l r) : HasDerivAt f (kernel (s+z)) z := by
    have hp : 0 < s+z := by linarith only [hl,hz.1]
    exact HasDerivAt.comp_const_add s z (hasDerivAt_Φ 1 hp).neg
  obtain ⟨η,hη,e⟩ := exists_hasDerivAt_eq_slope f (fun z => kernel (s+z)) hlr
    (fun z hz => (deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz => deriv z (Ioo_subset_Icc_self hz))
  have eq := (eq_div_iff (sub_ne_zero.mpr hlr.ne')).mp e
  change kernel (s+η)*(r-l) = -Φ 1 (s+r)- -Φ 1 (s+l) at eq
  refine ⟨η,hη,?_⟩
  unfold bandDerivative
  linear_combination -eq

/-- After normalization by column widths, the mixed differences of one row
band obey both comparisons with the same factor for every row band. -/
theorem row_compare {u v a b t : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (ha : 0 < a) (hab : a ≤ b) (hlt : a^3 < t) (htr : t < b^3)
    (mp : 0 ≤ bandDiff u v t (b^3)) :
    bandDiff u v t (b^3)*(t-a^3) ≤ bandDiff u v (a^3) t*(b^3-t) ∧
    bandDiff u v (a^3) t*(b^3-t) ≤ (b/a)^5*(bandDiff u v t (b^3)*(t-a^3)) := by
  have hapos : 0 < a^3 := pow_pos ha 3
  have htpos : 0 < t := hapos.trans hlt
  have hbpos : 0 < b^3 := htpos.trans htr
  have hd {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (s : ℝ) (hs : s ∈ Icc u v) :
      HasDerivAt (band l r) (bandDerivative l r s) s :=
    band_hasDerivAt (add_pos_of_nonneg_of_pos (hu.trans hs.1) hl)
      (add_pos_of_nonneg_of_pos (hu.trans hs.1) hr)
  obtain ⟨s,hs,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (band (a^3) t) (bandDerivative (a^3) t) huv
    (fun s hs => (hd hapos htpos s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd hapos htpos s (Ioo_subset_Icc_self hs))
    (band t (b^3)) (bandDerivative t (b^3))
    (fun s hs => (hd htpos hbpos s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd htpos hbpos s (Ioo_subset_Icc_self hs))
  have hs0 : 0 ≤ s := hu.trans hs.1.le
  obtain ⟨η,hη,hl⟩ := bandDerivative_eq_kernel hlt (add_pos_of_nonneg_of_pos hs0 hapos)
  obtain ⟨ζ,hζ,hr⟩ := bandDerivative_eq_kernel htr (add_pos_of_nonneg_of_pos hs0 htpos)
  change bandDiff u v t (b^3)*bandDerivative (a^3) t s =
    bandDiff u v (a^3) t*bandDerivative t (b^3) s at eq
  rw [hl,hr] at eq
  have ax : a^3 ≤ s+η := by linarith only [hs0,hη.1]
  have xy : s+η ≤ s+ζ := by linarith only [hη.2,hζ.1]
  have width : (s+ζ)-(s+η) ≤ b^3-a^3 := by linarith only [hη.1,hζ.2]
  obtain ⟨kl,kr⟩ := kernel_comparison ha hab ax xy width
  have kp := kernel_pos ((hapos.trans_le ax).trans_le xy)
  have mpos : 0 ≤ bandDiff u v t (b^3)*(t-a^3) := mul_nonneg mp (sub_nonneg.mpr hlt.le)
  constructor
  · apply le_of_mul_le_mul_right _ kp
    nlinarith only [eq,mul_le_mul_of_nonneg_left kl mpos]
  · apply le_of_mul_le_mul_right _ kp
    nlinarith only [eq,mul_le_mul_of_nonneg_left kr mpos]

#print axioms row_compare

end OMA.SemiMagicCubes.WholeSquareMixedDistortion
