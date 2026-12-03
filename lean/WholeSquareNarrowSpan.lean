import WholeSquareSpectralSmithOverlap

/-! Integral depth and archimedean floors in the narrow-span regime. -/
namespace OMA.SemiMagicCubes.WholeSquareNarrowSpan

open ResearchClaims WholeSquareMixedMinor WholeSquareOuterSpanFloor
open WholeSquareSpectralSmithOverlap (grid_lines shapeProduct)
open WholeSquareDeterminantLattices (lowerGap upperGap curvature curvature_bound)

private theorem cube_mono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

theorem span_product_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    139968*(g 0 0)^16 < 5*(horizontalSpan g*verticalSpan g)^3 := by
  let u := lowerGap (SixGaps.transpose g)
  let r := upperGap (SixGaps.transpose g)
  let v := lowerGap g
  let s := upperGap g
  have up : 0 < u := sub_pos.mpr (cube_mono (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)))
  have rp : 0 < r := sub_pos.mpr (cube_mono (hg.2.2.2.1 0 (by decide : (1:Fin 3)<2)))
  have vp : 0 < v := sub_pos.mpr (cube_mono (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))
  have sp : 0 < s := sub_pos.mpr (cube_mono (hg.2.2.1 0 (by decide : (1:Fin 3)<2)))
  have hv : verticalSpan g=u+r := by dsimp [verticalSpan,u,r,lowerGap,upperGap,SixGaps.transpose]; ring
  have hh : horizontalSpan g=v+s := by dsimp [horizontalSpan,v,s,lowerGap,upperGap]; ring
  have hD : SixGaps.gapProduct g = shapeProduct u r v s := (grid_lines hg).2.2
  have a : 4*u*r ≤ (u+r)^2 := by nlinarith only [sq_nonneg (u-r)]
  have b : 4*v*s ≤ (v+s)^2 := by nlinarith only [sq_nonneg (v-s)]
  have h : 16*SixGaps.gapProduct g ≤ (horizontalSpan g*verticalSpan g)^3 := by
    rw [hD,hh,hv]
    calc
      _ = ((4*u*r)*(u+r))*((4*v*s)*(v+s)) := by unfold shapeProduct; ring
      _ ≤ ((u+r)^2*(u+r))*((v+s)^2*(v+s)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right a (by positivity)
        · exact mul_le_mul_of_nonneg_right b (by positivity)
        · positivity
        · positivity
      _ = _ := by ring
  have k := WholeSquareMixedDivisors.normalized_minor hg
  have low := (mul_le_mul_of_nonneg_left k.2
    (by have := hg.2.1 0 0; positivity : 0≤243*(g 0 0)^16)).trans_lt (magnitude_int hg).1
  nlinarith only [h,low]

/-- One reduced adjacent-gap weight sum controls the curvature at each row. -/
theorem one_axis_curvature {g : Grid ℤ} (hg : SortedRootGrid g) {d p q : ℤ}
    (dp : 0<d) (e₀ : lowerGap g=d*p) (e₁ : upperGap g=d*q) (i : Fin 3) :
    36*(g i 0)^5 ≤ (p+q)*(horizontalSpan g)^2 := by
  let h := lowerGap g
  let k := upperGap g
  let U := horizontalSpan g
  have z : h+k=U := by dsimp [h,k,U,lowerGap,upperGap,horizontalSpan]; ring
  have up : 0<U := (ResidualGapProduct.gap_pos hg 1).2
  have up' : 0<h+k := z.symm ▸ up
  obtain ⟨wp,wcap⟩ := curvature_bound hg i
  have wd : d ∣ curvature g i := by
    unfold curvature
    rw [e₀,e₁]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have size := Int.le_of_dvd wp wd
  have a := hg.2.1 i 0
  have low : 36*(g i 0)^5*d ≤ U^3 := by
    calc
      _ = 4*((9*(g i 0)^5)*d) := by ring
      _ ≤ 4*((9*(g i 0)^5)*curvature g i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left size (by positivity)) (by decide)
      _ ≤ 4*(h*k*(h+k)) := mul_le_mul_of_nonneg_left wcap (by decide)
      _ = (4*h*k)*(h+k) := by ring
      _ ≤ (h+k)^2*(h+k) := mul_le_mul_of_nonneg_right
        (by nlinarith only [sq_nonneg (h-k)]) up'.le
      _ = U^3 := by rw [z]; ring
  have fac : U=d*(p+q) := by
    rw [←z]
    dsimp [h,k]
    rw [e₀,e₁]
    ring
  apply le_of_mul_le_mul_right _ dp
  calc
    _ ≤ U^3 := low
    _ = U^2*U := by ring
    _ = U^2*(d*(p+q)) := congrArg (fun t : ℤ => U^2*t) fac
    _ = _ := by ring

/-- If the vertical span is the larger one, the final row starts
at a root whose cube is at least half the largest cube. -/
theorem terminal_row {g : Grid ℤ} (hg : SortedRootGrid g)
    (ord : horizontalSpan g ≤ verticalSpan g) :
    (g 2 2)^3 ≤ 2*(g 2 0)^3 ∧ 3*(g 2 2)^2 < horizontalSpan g := by
  let a := g 0 0
  let b := g 2 0
  let Z := g 2 2
  let U := horizontalSpan g
  let V := verticalSpan g
  have bp : 0<b := hg.2.1 2 0
  have zp : 0<Z := hg.2.1 2 2
  have bz : b<Z := hg.2.2.1 2 (by decide)
  have v : V=b^3-a^3 := rfl
  have h := span_sum hg
  have e : Z^3≤2*b^3 := by
    have ap : 0<a^3 := pow_pos (hg.2.1 0 0) 3
    change Z^3-a^3=V+U at h
    change U≤V at ord
    linarith only [h,ord,v,ap]
  have zbound : Z^2<2*b^2 := by
    apply cube_mono.lt_iff_lt.mp
    have sq := pow_le_pow_left₀ (pow_nonneg zp.le 3) e 2
    calc
      _ = (Z^3)^2 := by ring
      _ ≤ (2*b^3)^2 := sq
      _ < (2*b^2)^3 := by nlinarith only [pow_pos bp 6]
  have ub : U=Z^3-b^3 := by
    change Z^3-a^3=V+U at h
    linarith only [h,v]
  have wz : 2≤Z-b := by
    have p := hg.2.2.1 2 (by decide : (0:Fin 3)<1)
    have q := hg.2.2.1 2 (by decide : (1:Fin 3)<2)
    dsimp only [Z,b]
    omega
  have q : 3*b^2≤Z^2+Z*b+b^2 := by
    have s := pow_le_pow_left₀ bp.le bz.le 2
    have p := mul_le_mul_of_nonneg_right bz.le bp.le
    nlinarith only [s,p]
  refine ⟨e,?_⟩
  change 3*Z^2<U
  calc
    _ < 3*(2*b^2) := mul_lt_mul_of_pos_left zbound (by decide)
    _ = 2*(3*b^2) := by ring
    _ ≤ (Z-b)*(Z^2+Z*b+b^2) := mul_le_mul wz q (by positivity) (by omega)
    _ = U := by rw [ub]; ring

theorem one_wide_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (ord : horizontalSpan g ≤ verticalSpan g) (wide : (g 0 0)^3 ≤ verticalSpan g) :
    (g 2 2)^5 < horizontalSpan g*verticalSpan g := by
  let Z := g 2 2
  let U := horizontalSpan g
  let V := verticalSpan g
  have vz : Z^3≤3*V := by
    have e := span_sum hg
    change Z^3-(g 0 0)^3=V+U at e
    change U≤V at ord
    change (g 0 0)^3≤V at wide
    linarith only [e,ord,wide]
  have vp : 0<V := (ResidualGapProduct.gap_pos hg 1).1
  have zp : 0<Z := hg.2.1 2 2
  have w := (terminal_row hg ord).2
  change (Z:ℤ)^5<U*V
  calc
    _ = Z^2*Z^3 := by ring
    _ ≤ Z^2*(3*V) := mul_le_mul_of_nonneg_left vz (sq_nonneg _)
    _ = (3*Z^2)*V := by ring
    _ < _ := mul_lt_mul_of_pos_right w vp

theorem one_wide_weighted_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (ord : horizontalSpan g ≤ verticalSpan g) (wide : (g 0 0)^3 ≤ verticalSpan g)
    {d p q : ℤ} (dp : 0<d) (e₀ : lowerGap g=d*p) (e₁ : upperGap g=d*q) :
    (g 2 2)^11 ≤ (p+q)*(horizontalSpan g*verticalSpan g)^2 := by
  let b := g 2 0
  let Z := g 2 2
  let V := verticalSpan g
  let U := horizontalSpan g
  have bp : 0<b := hg.2.1 2 0
  have zp : 0<Z := hg.2.1 2 2
  have vp : 0<V := (ResidualGapProduct.gap_pos hg 1).1
  have up : 0<U := (ResidualGapProduct.gap_pos hg 1).2
  have bc : Z^3≤2*b^3 := (terminal_row hg ord).1
  have zbound : Z^5<4*b^5 := by
    apply cube_mono.lt_iff_lt.mp
    have pw := pow_le_pow_left₀ (pow_nonneg zp.le 3) bc 5
    calc
      _ = (Z^3)^5 := by ring
      _ ≤ (2*b^3)^5 := pw
      _ < (4*b^5)^3 := by nlinarith only [pow_pos bp 15]
  have vz : Z^3≤3*V := by
    have e := span_sum hg
    change Z^3-(g 0 0)^3=V+U at e
    change U≤V at ord
    change (g 0 0)^3≤V at wide
    linarith only [e,ord,wide]
  have cur : 36*b^5≤(p+q)*U^2 := one_axis_curvature hg dp e₀ e₁ 2
  have s := pow_le_pow_left₀ (pow_nonneg zp.le 3) vz 2
  have g : Z^6≤9*V^2 := by simpa only [←pow_mul,mul_pow,show (3:ℕ)*2=6 by decide,show (3:ℤ)^2=9 by decide] using s
  have lo : 9*Z^5≤(p+q)*U^2 := by linarith only [zbound,cur]
  have ps : 0≤(p+q)*U^2 := (by positivity : 0≤9*Z^5).trans lo
  apply Int.le_of_mul_le_mul_left _ (by decide : (0:ℤ)<9)
  calc
    _ = (9*Z^5)*Z^6 := by ring
    _ ≤ ((p+q)*U^2)*(9*V^2) := mul_le_mul lo g (by positivity) ps
    _ = _ := by ring

/-- The subcritical area hypothesis gives an absolute height cutoff on
the wide-axis branch using only the other axis's reduced weights. -/
theorem one_wide_cutoff {g : Grid ℤ} (hg : SortedRootGrid g)
    (ord : horizontalSpan g ≤ verticalSpan g) (wide : (g 0 0)^3 ≤ verticalSpan g)
    {d p q C : ℤ} (dp : 0<d) (e₀ : lowerGap g=d*p) (e₁ : upperGap g=d*q)
    (cap : (horizontalSpan g*verticalSpan g)^5 ≤ C*(g 2 2)^27) :
    g 2 2 ≤ (p+q)^5*C^2 := by
  let Z := g 2 2
  let W := horizontalSpan g*verticalSpan g
  let P := p+q
  have zp : 0<Z := hg.2.1 2 2
  have wp : 0<W := mul_pos (ResidualGapProduct.gap_pos hg 1).2 (ResidualGapProduct.gap_pos hg 1).1
  have b : Z^11≤P*W^2 := one_wide_weighted_floor hg ord wide dp e₀ e₁
  have pp : 0≤P := nonneg_of_mul_nonneg_left ((pow_nonneg zp.le 11).trans b) (pow_pos wp 2)
  have f := pow_le_pow_left₀ (pow_nonneg zp.le 11) b 5
  have h := pow_le_pow_left₀ (pow_nonneg wp.le 5) cap 2
  apply le_of_mul_le_mul_right _ (pow_pos zp 54)
  calc
    _ = (Z^11)^5 := by dsimp only [Z]; ring
    _ ≤ (P*W^2)^5 := f
    _ = P^5*(W^5)^2 := by dsimp only [P,W]; ring
    _ ≤ P^5*(C*Z^27)^2 := mul_le_mul_of_nonneg_left h (pow_nonneg pp 5)
    _ = _ := by dsimp only [P,Z]; ring

/-- After scaling by the least root, the ordinary step for a fixed cube
increment lies within a quadratic error of the linear tangent step. -/
theorem normalized_step_error {b h u : ℝ} (hb : 1≤b) (hh : 0≤h) (small : u≤1)
    (eq : u=h*(3*b^2+3*b*h+h^2)) :
    0≤u/(3*b^2)-h ∧ u/(3*b^2)-h≤(4/27)*u^2 := by
  have bp : 0<b := by linarith
  have hB : 0<3*b^2 := by positivity
  have hB1 : 1≤b^2 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hb 2
  have low : 3*b^2*h≤u := by
    have d := mul_nonneg hh (show 0≤3*b*h+h^2 by positivity)
    nlinarith only [eq,d]
  have hU : 3*h≤u := by
    exact (by have d := mul_le_mul_of_nonneg_right hB1 hh; linarith only [d] :
      3*h≤3*b^2*h).trans low
  have hn : h≤b := by linarith only [hU,small,hb]
  have rex : u/(3*b^2)-h = (3*b*h^2+h^3)/(3*b^2) := by
    field_simp [bp.ne']
    linarith only [eq]
  have non : 0≤(3*b*h^2+h^3)/(3*b^2) := by positivity
  rw [rex]
  refine ⟨non, (div_le_iff₀ hB).mpr ?_⟩
  have bsq_nonneg : 0≤b^2 := sq_nonneg b
  have hcube : h^3≤b*h^2 := calc
    _ = h*h^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (sq_nonneg h)
  have hs : 9*h^2≤u^2 := by
    have l := pow_le_pow_left₀ (by positivity : 0≤3*h) hU 2
    simpa only [mul_pow,show (3:ℝ)^2=9 by norm_num] using l
  have bb : b≤b^2 := by
    have l := mul_le_mul_of_nonneg_right hb bp.le
    simpa only [one_mul,pow_two] using l
  calc
    _ ≤ 4*b*h^2 := by linarith only [hcube]
    _ ≤ 4*b^2*h^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bb (by norm_num)) (sq_nonneg h)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hs bsq_nonneg]

/-- The two adjacent steps in two different rows cannot both attain
the same proposed rational scale. -/
theorem rational_steps_nonzero {g : Grid ℤ} (hg : SortedRootGrid g) {i k : Fin 3}
    (ik : i<k) (p q : ℤ) (qn : q≠0) :
    q*(g k 1-g k 0)-p*(g i 1-g i 0)≠0 ∨
      q*(g k 2-g k 1)-p*(g i 2-g i 1)≠0 := by
  have sec : 0<WholeSquareSecantArea.area (g i) (g k) :=
    (WholeSquareSecantArea.secant_area (hg.2.2.1 i) (hg.2.2.1 k) (hg.2.1 i 0) (hg.2.1 k 0)
      (sub_pos.mpr (cube_mono (hg.2.2.2.1 0 ik)))
      (fun j => by linarith only [AxialSearch.rectangle hg i k 0 j])).1
  by_contra! h
  have no : q*WholeSquareSecantArea.area (g i) (g k)=0 := by
    unfold WholeSquareSecantArea.area
    linear_combination (g i 1-g i 0)*h.2-(g i 2-g i 1)*h.1
  exact mul_ne_zero qn sec.ne' no

/-- The cubic rectangle relation gives the same exact modulus in all
four mixed differences of the root displacements. -/
theorem displacement_congruence {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 2) :
    (3*g 0 0 : ℤ) ∣ m (fun r s => (g r s-g 0 0)^3) i j := by
  let a := g 0 0
  let e (r s : Fin 3) := g r s-a
  have h : m (fun r s => (e r s)^3) i j =
      (3*a)*(-(m (fun r s => (e r s)^2) i j)-a*m e i j) := by
    unfold m
    dsimp [e,a]
    linear_combination -(AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ)
  exact ⟨_,h⟩

theorem displacement_minor_congruence {g : Grid ℤ} (hg : SortedRootGrid g) :
    (3*g 0 0 : ℤ)^2 ∣ minor (fun r s => (g r s-g 0 0)^3) := by
  rw [minor,pow_two]
  exact dvd_sub (mul_dvd_mul (displacement_congruence hg 0 0) (displacement_congruence hg 1 1))
    (mul_dvd_mul (displacement_congruence hg 0 1) (displacement_congruence hg 1 0))

#print axioms span_product_floor
#print axioms one_axis_curvature
#print axioms terminal_row
#print axioms one_wide_floor
#print axioms one_wide_weighted_floor
#print axioms one_wide_cutoff
#print axioms normalized_step_error
#print axioms rational_steps_nonzero
#print axioms displacement_congruence
#print axioms displacement_minor_congruence

end OMA.SemiMagicCubes.WholeSquareNarrowSpan
