import WholeSquareOuterSlopeAdaptiveJoin

/-! A choice of two bounded slope charts per axis, using the longer cube gap. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeAdaptiveSigns

open ResearchClaims PrimitiveRoots WholeSquareOuterSlopeGrid WholeSquareOuterSlopeCharts
open WholeSquareOuterSlopeSignedGrid WholeSquareOuterSlopeSignedBound
open WholeSquareOuterSlopeAdaptiveDepth (H V N N_pos)
open WholeSquareOuterSlopeAdaptiveJoin (extension corner_scale_dvd whole_frame_budget)
open WholeSquareOuterSlopeAllCharts (budget)

abbrev I := Fin 3

def longOmit (g : Grid ℤ) : I :=
  if g 0 1^3-g 0 0^3 ≤ g 0 2^3-g 0 1^3 then 0 else 2

def Allowed (g : Grid ℤ) (j : I) : Prop := j=1 ∨ j=longOmit g

private theorem right_step {a x b : ℤ} (a0 : 0≤a) (ax : a<x)
    (long : x^3-a^3≤b^3-x^3) : x-a≤4*(b-x) := by
  by_contra! h
  have cmp : 4*b<5*x-a := by linarith only [h]
  have cube := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) cmp
  have p : 0<144*a^2*(x-a)+84*a*(x-a)^2+3*(x-a)^3 := by
    have d := sub_pos.mpr ax
    positivity
  nlinarith only [p,cube,long]

private theorem left_step {a x b : ℤ} (x0 : 0<x) (ax : a<x)
    (long : b^3-x^3≤x^3-a^3) : b-x≤x-a := by
  by_contra! h
  have cmp : 2*x-a<b := by linarith only [h]
  have cube := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) cmp
  have p : 0<6*x*(x-a)^2 := by
    have d := sub_pos.mpr ax
    positivity
  nlinarith only [p,cube,long]

private theorem slope_bound {a x b : ℤ} (ab : a<b) (h : |x-a|≤4*(b-a)) :
    |WholeSquareOuterSlopeDenominators.slope a x b|≤4 := by
  have p : (0:ℚ)<(b:ℚ)-(a:ℚ) := by exact_mod_cast sub_pos.mpr ab
  unfold WholeSquareOuterSlopeDenominators.slope
  rw [abs_div,abs_of_pos p,div_le_iff₀ p]
  exact_mod_cast h

/-- Keeping the larger adjacent cube gap bounds the signed slope on
all three parallel lines. The usual inner slope is bounded as well. -/
theorem allowed_row_slope {g : Grid ℤ} (hg : SortedRootGrid g) {j : I}
    (jAllowed : Allowed g j) (r : I) :
    |hSlope g middle (chartAxis j) r|≤4 := by
  let a := g r 0
  let x := g r 1
  let b := g r 2
  have ap : 0≤a := (hg.2.1 r 0).le
  have xp : 0<x := hg.2.1 r 1
  have ax : a<x := hg.2.2.1 r (by decide : (0:I)<1)
  have xb : x<b := hg.2.2.1 r (by decide : (1:I)<2)
  have A : x^3-a^3=g 0 1^3-g 0 0^3 := by
    dsimp [a,x]; linarith only [AxialSearch.rectangle hg r 0 1 0]
  have B : b^3-x^3=g 0 2^3-g 0 1^3 := by
    dsimp [x,b]; linarith only [AxialSearch.rectangle hg r 0 2 1]
  rcases jAllowed with rfl|e
  · change |WholeSquareOuterSlopeDenominators.slope a x b|≤4
    apply slope_bound (ax.trans xb)
    rw [abs_of_pos (sub_pos.mpr ax)]
    linarith only [ax,xb]
  unfold longOmit at e
  split at e
  · rename_i h
    subst j
    change |WholeSquareOuterSlopeDenominators.slope x a b|≤4
    apply slope_bound xb
    rw [abs_of_neg (sub_neg.mpr ax)]
    have w := right_step ap ax (by rwa [A,B])
    linarith only [w]
  · rename_i h
    subst j
    change |WholeSquareOuterSlopeDenominators.slope a b x|≤4
    apply slope_bound ax
    rw [abs_of_pos (sub_pos.mpr (ax.trans xb))]
    have w := left_step xp ax (by rw [A,B]; exact le_of_not_ge h)
    linarith only [w,ax]

private theorem clear_abs {s : ℚ} {n : ℕ} (dv : s.den∣n) (b : |s|≤4) :
    |numerator s n|≤4*(n:ℤ) := by
  have h : |(numerator s n:ℚ)|≤4*(n:ℚ) := by
    rw [num_eq dv,abs_mul,abs_of_nonneg (show (0:ℚ)≤(n:ℚ) from Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)
  exact_mod_cast h

theorem allowed_costs {g : Grid ℤ} (hg : SortedRootGrid g) {i j : I}
    (iAllowed : Allowed (transpose g) i) (jAllowed : Allowed g j) :
    extension g i j≤17*(N g i j:ℤ) ∧
      hCost g (chartAxis i) (chartAxis j)≤9*(H g i j:ℤ) ∧
      vCost g (chartAxis i) (chartAxis j)≤9*(V g i j:ℤ) := by
  let e := chartAxis i
  let f := chartAxis j
  let h := H g i j
  let v := V g i j
  let n := N g i j
  have hr (a : I) : |hSlope g e f a|≤4 := allowed_row_slope hg jAllowed (e a)
  have vr (a : I) : |vSlope g e f a|≤4 :=
    allowed_row_slope (AxialSearch.transpose_grid hg) iAllowed (f a)
  have h₀ : (hSlope g e f 0).den∣h := Nat.dvd_lcm_left _ _
  have h₂ : (hSlope g e f 2).den∣h := Nat.dvd_lcm_right _ _
  have v₀ : (vSlope g e f 0).den∣v := Nat.dvd_lcm_left _ _
  have v₂ : (vSlope g e f 2).den∣v := Nat.dvd_lcm_right _ _
  have hn : h∣n := Nat.dvd_lcm_left _ _
  have vn : v∣n := Nat.dvd_lcm_right _ _
  constructor
  · have a := clear_abs (h₀.trans hn) (hr 0)
    have b := clear_abs (h₂.trans hn) (hr 2)
    have c := clear_abs (v₀.trans vn) (vr 0)
    have d := clear_abs (v₂.trans vn) (vr 2)
    change (n:ℤ)+_+_+_+_≤17*(n:ℤ)
    linarith only [a,b,c,d]
  constructor
  · have a := clear_abs h₀ (hr 0)
    have b := clear_abs h₂ (hr 2)
    change (h:ℤ)+|numerator (hSlope g e f 0) h|+|numerator (hSlope g e f 2) h|≤9*(h:ℤ)
    linarith only [a,b]
  · have a := clear_abs v₀ (vr 0)
    have b := clear_abs v₂ (vr 2)
    change (v:ℤ)+|numerator (vSlope g e f 0) v|+|numerator (vSlope g e f 2) v|≤9*(v:ℤ)
    linarith only [a,b]

def heightConstant : ℤ := 34*39366*9^23

/-- Four frames are available uniformly. Retain the exact corner content
and both directional denominators in the full-grid height estimate. -/
theorem allowed_joint_height {g : Grid ℤ} (hg : SortedRootGrid g) {i j : I}
    (iAllowed : Allowed (transpose g) i) (jAllowed : Allowed g j) :
    (g 2 2)^2≤heightConstant^2*(content g i j:ℤ)^2*((H g i j:ℤ)*(V g i j:ℤ))^23 := by
  let e := chartAxis i
  let f := chartAxis j
  let n : ℤ := N g i j
  let M : ℤ := content g i j
  let E := extension g i j
  let B := budget g i j
  let h : ℤ := 9*(H g i j:ℤ)
  let v : ℤ := 9*(V g i j:ℤ)
  have np : 0<n := Int.natCast_pos.mpr (N_pos g i j)
  have mp : 0≤M := Int.natCast_nonneg _
  obtain ⟨ec,Sh,Sv⟩ := allowed_costs hg iAllowed jAllowed
  have Sh0 : 0≤hCost g e f := (hCost_pos g e f).le
  have Sv0 : 0≤vCost g e f := (vCost_pos g e f).le
  have E0 : 0≤E := by unfold E extension; positivity
  have bc (q : Grid ℤ) (a b : Axis) : 0≤directionalCost q a b := by
    have h := hCost_pos q a b
    have v := vCost_pos q a b
    unfold directionalCost hDelta vDelta
    positivity
  have a : directionalCost g e f≤39366*h^7*v^16 := calc
    _ ≤ 39366*hCost g e f^7*vCost g e f^16 := directionalCost_le g e f
    _ ≤ _ := by gcongr
  have b : directionalCost (transpose g) f e≤39366*v^7*h^16 := calc
    _ ≤ 39366*vCost g e f^7*hCost g e f^16 := directionalCost_le (transpose g) f e
    _ ≤ _ := by gcongr
  have Bcap : B≤39366^2*h^23*v^23 := calc
    _ ≤ (39366*h^7*v^16)*(39366*v^7*h^16) :=
      mul_le_mul a b (bc _ _ _) (by positivity)
    _ = _ := by ring
  have B0 : 0≤B := mul_nonneg (bc _ _ _) (bc _ _ _)
  apply (mul_le_mul_iff_left₀ (pow_pos np 2)).mp
  calc
    (g 2 2)^2*n^2 ≤ 4*E^2*M^2*B := whole_frame_budget hg i j
    _ ≤ 4*(17*n)^2*M^2*(39366^2*h^23*v^23) := by gcongr
    _ = _ := by unfold heightConstant; dsimp [h,v,M]; ring

/-- Bounding the corner content and the two directional lcms by the
joined lcm preserves the canonical denominator exponent. -/
theorem allowed_lcm_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) {i j : I}
    (iAllowed : Allowed (transpose g) i) (jAllowed : Allowed g j) :
    g 2 2≤heightConstant*(N g i j:ℤ)^24 := by
  let n : ℤ := N g i j
  have gp : 0<g 2 2 := hg.2.1 2 2
  have m : (content g i j:ℤ)≤n := Int.ofNat_le.mpr
    (Nat.le_of_dvd (N_pos g i j) (corner_scale_dvd hg prim i j))
  have hp : (H g i j:ℤ)≤n :=
    Int.ofNat_le.mpr (Nat.le_of_dvd (N_pos g i j) (Nat.dvd_lcm_left (H g i j) (V g i j)))
  have vp : (V g i j:ℤ)≤n :=
    Int.ofNat_le.mpr (Nat.le_of_dvd (N_pos g i j) (Nat.dvd_lcm_right (H g i j) (V g i j)))
  apply (sq_le_sq₀ gp.le (by unfold heightConstant; positivity)).mp
  calc
    _ ≤ heightConstant^2*(content g i j:ℤ)^2*((H g i j:ℤ)*(V g i j:ℤ))^23 :=
      allowed_joint_height hg iAllowed jAllowed
    _ ≤ heightConstant^2*n^2*(n*n)^23 := by gcongr
    _ = _ := by ring

/-- The two directional pools and the actual corner gcd can be bounded
jointly in the selected frame. -/
theorem allowed_joint_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {K : ℤ}
    (cap : ∃ i j : I, Allowed (transpose g) i ∧ Allowed g j ∧
      (content g i j:ℤ)^2*((H g i j:ℤ)*(V g i j:ℤ))^23≤K*g 2 2) :
    g 2 2≤heightConstant^2*K := by
  obtain ⟨i,j,hi,hj,h⟩ := cap
  apply le_of_mul_le_mul_right _ (hg.2.1 2 2)
  calc
    _ = (g 2 2)^2 := by ring
    _ ≤ heightConstant^2*((content g i j:ℤ)^2*((H g i j:ℤ)*(V g i j:ℤ))^23) := by
      simpa only [mul_assoc] using allowed_joint_height hg hi hj
    _ ≤ heightConstant^2*(K*g 2 2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- This is the remaining uniform power estimate on the four frames
whose extrapolation is bounded by the positive cube gaps. -/
theorem allowed_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) {K : ℤ}
    (cap : ∃ i j : I, Allowed (transpose g) i ∧ Allowed g j ∧ (N g i j:ℤ)^25≤K*g 2 2) :
    g 2 2≤heightConstant*(heightConstant*K)^24 := by
  obtain ⟨i,j,hi,hj,h⟩ := cap
  let n : ℤ := N g i j
  have np : 0<n := Int.natCast_pos.mpr (N_pos g i j)
  have a := allowed_lcm_height hg prim hi hj
  have d : g 2 2*n≤g 2 2*(heightConstant*K) := calc
    _ ≤ (heightConstant*n^24)*n := mul_le_mul_of_nonneg_right a np.le
    _ = heightConstant*n^25 := by ring
    _ ≤ heightConstant*(K*g 2 2) := mul_le_mul_of_nonneg_left h (by unfold heightConstant; positivity)
    _ = _ := by ring
  have q := (mul_le_mul_iff_right₀ (hg.2.1 2 2)).mp d
  have c : 0≤heightConstant := by unfold heightConstant; positivity
  exact a.trans (by gcongr)

#print axioms allowed_row_slope
#print axioms allowed_costs
#print axioms allowed_joint_height
#print axioms allowed_lcm_height
#print axioms allowed_joint_cutoff
#print axioms allowed_cutoff

end OMA.SemiMagicCubes.WholeSquareOuterSlopeAdaptiveSigns
