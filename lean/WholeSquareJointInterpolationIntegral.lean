import WholeSquareJointInterpolationWeighted
import WholeSquareTwistMenuDescentStripHeight

/-! The two axis bounds and integral credit from any two strips
through the centering corner. -/
namespace OMA.SemiMagicCubes.WholeSquareJointInterpolation

open ResearchClaims PrimitiveRoots WholeSquareTwistMenuDescentStrip
open WholeSquareMixedMinor (minor)

theorem centered_as_det {R : Type} [CommRing R] (g : Grid R) (r : R) :
    shiftForm g r=(Matrix.of (fun i j => g i j-r)).det := by
  simp only [shiftForm,Matrix.det_fin_three,Matrix.of_apply,minor,WholeSquareMixedMinor.m,
    show (0 : Fin 2).castSucc=0 from rfl,show (1 : Fin 2).castSucc=1 from rfl,
    show (0 : Fin 2).succ=1 from rfl,show (1 : Fin 2).succ=2 from rfl]
  ring

theorem shift_transpose {R : Type} [CommRing R] (g : Grid R) (r : R) :
    shiftForm (fun i j => g j i) r=shiftForm g r := by
  rw [centered_as_det,centered_as_det]
  exact Matrix.det_transpose (Matrix.of (fun i j => g i j-r))

private theorem cast_grid {g : Grid ℤ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => (g i j : ℝ)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l e
    apply hg.1
    change (g i j : ℝ) = g k l at e
    exact_mod_cast e
  · intro i j; dsimp only; exact_mod_cast hg.2.1 i j
  · intro i j k h; dsimp only; exact_mod_cast hg.2.2.1 i h
  · intro j i k h; dsimp only; exact_mod_cast hg.2.2.2.1 j h
  · intro i j; dsimp only; exact_mod_cast hg.2.2.2.2 i j

private theorem cast_shift (g : Grid ℤ) (r : ℤ) :
    ((shiftForm g r:ℤ):ℝ)=shiftForm (fun i j => (g i j:ℝ)) (r:ℝ) := by
  simp only [centered_as_det,Matrix.det_fin_three,Matrix.of_apply]
  push_cast <;> rfl

theorem far_center_positive_int {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < shiftForm g (g 2 2) := by
  have h := far_center_positive (cast_grid hg)
  change 0<shiftForm (fun i j => (g i j:ℝ)) ((g 2 2:ℤ):ℝ) at h
  rw [← cast_shift] at h
  exact_mod_cast h

theorem far_center_weighted_int {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 2 0^2*g 0 1^7*shiftForm g (g 2 2) < 5*axisSpan g*rootSpan g := by
  have h := far_center_weighted (cast_grid hg)
  simp only [axisSpan,rootSpan] at h ⊢
  rw [← cast_shift] at h
  exact_mod_cast h

private theorem two_row_factors {g : Grid ℤ} {r : Fin 3} {d : ℤ}
    (dv : ∀ i j, i ≠ r → d ∣ g i j) : d^2 ∣ (Matrix.of g).det := by
  let c (i : Fin 3) : ℤ := if i ≠ r then d else 1
  have h (i j : Fin 3) : c i ∣ g i j := by
    by_cases q : i=r
    · simpa [c,q] using (one_dvd (g i j))
    · simpa [c,q] using dv i j q
  let a : Matrix (Fin 3) (Fin 3) ℤ := fun i j => g i j/(c i)
  have e : Matrix.of g = Matrix.of (fun i j => c i*a i j) := by
    ext i j
    exact (Int.mul_ediv_cancel' (h i j)).symm
  have p : (∏ i, c i)=d^2 := by
    fin_cases r <;> simp +decide [Fin.prod_univ_three,c,pow_two]
  have de : (Matrix.of (fun i j => c i*a i j)).det = (∏ i,c i)*a.det :=
    Matrix.det_mul_column c a
  rw [e,de,p]
  exact dvd_mul_right _ _

private theorem strip_square {g : Grid ℤ} {a : StripIndex} {d : ℤ}
    (az : retains a 2 2) (ad : stripContent g a d) :
    d^2 ∣ shiftForm g (g 2 2) := by
  rw [centered_as_det]
  cases a with
  | inl r =>
    apply two_row_factors (r:=r)
    intro i j h
    exact dvd_sub (ad i j h) (ad 2 2 az)
  | inr r =>
    have h := two_row_factors (g:=fun i j => g j i-g 2 2) (r:=r) (d:=d)
        (fun i j e => dvd_sub (ad j i e) (ad 2 2 az))
    change d^2 ∣ (Matrix.transpose (Matrix.of (fun i j => g i j-g 2 2))).det at h
    simpa only [Matrix.det_transpose] using h

theorem corner_strips_credit {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {a b : StripIndex} (ab : a ≠ b) (az : retains a 2 2) (bz : retains b 2 2)
    {d e : ℤ} (ad : stripContent g a d) (bd : stripContent g b e) :
    (d*e)^2 ∣ shiftForm g (g 2 2) := by
  rw [mul_pow]
  exact (strip_contents_coprime hg prim ab ad bd).pow.mul_dvd
    (strip_square az ad) (strip_square bz bd)

theorem corner_strips_product_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {a b : StripIndex} (ab : a ≠ b) (az : retains a 2 2) (bz : retains b 2 2)
    {d e : ℤ} (ad : stripContent g a d) (bd : stripContent g b e) :
    d*e ∣ g 2 2 :=
  (strip_contents_coprime hg prim ab ad bd).mul_dvd (ad 2 2 az) (bd 2 2 bz)

theorem joint_weighted_credit {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {a b : StripIndex} (ab : a ≠ b) (az : retains a 2 2) (bz : retains b 2 2)
    {d e : ℤ} (ad : stripContent g a d) (bd : stripContent g b e) :
    g 2 0^2*g 0 1^7*(d*e)^2 < 5*axisSpan g*rootSpan g ∧
      g 0 2^2*g 1 0^7*(d*e)^2 <
        5*axisSpan (SixGaps.transpose g)*rootSpan (SixGaps.transpose g) := by
  have l := Int.le_of_dvd (far_center_positive_int hg) (corner_strips_credit hg prim ab az bz ad bd)
  have h := far_center_weighted_int hg
  have ht := far_center_weighted_int (AxialSearch.transpose_grid hg)
  have u := mul_le_mul_of_nonneg_left l
    (mul_nonneg (sq_nonneg (g 2 0)) (pow_nonneg (hg.2.1 0 1).le 7))
  have v := mul_le_mul_of_nonneg_left l
    (mul_nonneg (sq_nonneg (g 0 2)) (pow_nonneg (hg.2.1 1 0).le 7))
  rw [shift_transpose g (g 2 2)] at ht
  exact ⟨u.trans_lt h,v.trans_lt ht⟩

private theorem root_span_to_cube_span {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 1 0^2*g 2 0^4*rootSpan g ≤ axisSpan (SixGaps.transpose g) := by
  let a := g 0 0
  let b := g 1 0
  let c := g 2 0
  have ap : 0<a := hg.2.1 0 0
  have bp : 0<b := hg.2.1 1 0
  have cp : 0<c := hg.2.1 2 0
  have ab : a<b := hg.2.2.2.1 0 (by decide)
  have bc : b<c := hg.2.2.2.1 0 (by decide)
  have rp : 0≤rootSpan g := by
    change 0≤(b-a)*(c-a)*(c-b)
    exact (mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr (ab.trans bc))) (sub_pos.mpr bc)).le
  have q₁ : b^2≤b^2+b*a+a^2 := by nlinarith only [mul_nonneg bp.le ap.le,sq_nonneg a]
  have q₂ : c^2≤c^2+c*a+a^2 := by nlinarith only [mul_nonneg cp.le ap.le,sq_nonneg a]
  have q₃ : c^2≤c^2+c*b+b^2 := by nlinarith only [mul_nonneg cp.le bp.le,sq_nonneg b]
  have p := mul_le_mul (mul_le_mul q₁ q₂ (sq_nonneg c) (by positivity)) q₃
    (sq_nonneg c) (by positivity)
  have h := mul_le_mul_of_nonneg_right p rp
  calc
    _ = (b^2*c^2*c^2)*rootSpan g := by dsimp [b,c]; ring
    _ ≤ ((b^2+b*a+a^2)*(c^2+c*a+a^2)*(c^2+c*b+b^2))*rootSpan g := h
    _ = _ := by
      simp only [axisSpan,SixGaps.transpose,rootSpan,a,b,c]
      ring

theorem six_gap_weighted {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 1 0^2*g 2 0^6*g 0 1^7*shiftForm g (g 2 2) <
      5*axisSpan g*axisSpan (SixGaps.transpose g) := by
  have h := far_center_weighted_int hg
  have k := root_span_to_cube_span hg
  have bp := hg.2.1 1 0
  have cp := hg.2.1 2 0
  have cube : StrictMono (fun u : ℤ => u^3) := Odd.strictMono_pow (by decide : Odd 3)
  have a : 0 < axisSpan g := by
    unfold axisSpan
    exact mul_pos (mul_pos (sub_pos.mpr (cube (hg.2.2.1 0 (by decide))))
      (sub_pos.mpr (cube (hg.2.2.1 0 (by decide))))) (sub_pos.mpr (cube (hg.2.2.1 0 (by decide))))
  calc
    _ = (g 1 0^2*g 2 0^4)*(g 2 0^2*g 0 1^7*shiftForm g (g 2 2)) := by ring
    _ < (g 1 0^2*g 2 0^4)*(5*axisSpan g*rootSpan g) := mul_lt_mul_of_pos_left h (by positivity)
    _ = (5*axisSpan g)*(g 1 0^2*g 2 0^4*rootSpan g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)

theorem joint_six_gap_credit {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {a b : StripIndex} (ab : a ≠ b) (az : retains a 2 2) (bz : retains b 2 2)
    {d e : ℤ} (ad : stripContent g a d) (bd : stripContent g b e) :
    max (g 1 0^2*g 2 0^6*g 0 1^7) (g 0 1^2*g 0 2^6*g 1 0^7)*(d*e)^2 <
      5*axisSpan g*axisSpan (SixGaps.transpose g) := by
  have l := Int.le_of_dvd (far_center_positive_int hg) (corner_strips_credit hg prim ab az bz ad bd)
  have h := six_gap_weighted hg
  have ht := six_gap_weighted (AxialSearch.transpose_grid hg)
  rw [shift_transpose g (g 2 2)] at ht
  change g 0 1^2*g 0 2^6*g 1 0^7*shiftForm g (g 2 2) <
    5*axisSpan (SixGaps.transpose g)*axisSpan g at ht
  have u := mul_le_mul_of_nonneg_left l
    (mul_nonneg (mul_nonneg (sq_nonneg (g 1 0)) (pow_nonneg (hg.2.1 2 0).le 6))
      (pow_nonneg (hg.2.1 0 1).le 7))
  have v := mul_le_mul_of_nonneg_left l
    (mul_nonneg (mul_nonneg (sq_nonneg (g 0 1)) (pow_nonneg (hg.2.1 0 2).le 6))
      (pow_nonneg (hg.2.1 1 0).le 7))
  rcases le_total (g 1 0^2*g 2 0^6*g 0 1^7) (g 0 1^2*g 0 2^6*g 1 0^7) with r | r
  · rw [max_eq_right r]
    nlinarith only [v,ht]
  · rw [max_eq_left r]
    exact u.trans_lt h

/-- Subtracting the integral center does not improve the reduced
denominator of the original determinant-to-minor ratio. -/
theorem centered_common_divisors (g : Grid ℤ) (r m : ℤ) :
    (m ∣ shiftForm g r) ∧ (m ∣ minor g) ↔
      (m ∣ (Matrix.of g).det) ∧ (m ∣ minor g) := by
  constructor
  · rintro ⟨x,y⟩
    have e : (Matrix.of g).det=shiftForm g r+r*minor g := by unfold shiftForm; ring
    exact ⟨e.symm ▸ dvd_add x (y.mul_left r),y⟩
  · rintro ⟨x,y⟩
    exact ⟨dvd_sub x (y.mul_left r),y⟩

#print axioms centered_as_det
#print axioms shift_transpose
#print axioms far_center_positive_int
#print axioms far_center_weighted_int
#print axioms corner_strips_credit
#print axioms corner_strips_product_dvd
#print axioms joint_weighted_credit
#print axioms six_gap_weighted
#print axioms joint_six_gap_credit
#print axioms centered_common_divisors

end OMA.SemiMagicCubes.WholeSquareJointInterpolation
