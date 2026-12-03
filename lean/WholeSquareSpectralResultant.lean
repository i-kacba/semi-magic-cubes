import WholeSquareSpectralDenominator

/-! The two physical spectral differences as affine functions of the base cube. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralResultant

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCyclicGrowth (a b c x y z cube_balance)
open scoped BigOperators

section Formulas

variable {K : Type*} [CommRing K]

def slopeX (v w h j : K) := w*j-v*h
def slopeY (v w h j : K) := h*(w-v)+j*v
def offsetX (v w h j : K) := h*j*(w-v)+v*w*(j-h)
def offsetY (v w h j : K) := j*w*(h+v)
def formX (v w h j T : K) := slopeX v w h j*T+offsetX v w h j
def formY (v w h j T : K) := slopeY v w h j*T+offsetY v w h j

def axis (v w : K) := v*w*(w-v)
def quad (v w : K) := (w-v)^2+v*w

def resultant (v w h j : K) :=
  slopeX v w h j*offsetY v w h j-offsetX v w h j*slopeY v w h j

theorem resultant_factor (v w h j : K) :
    resultant v w h j = axis h j*quad v w+axis v w*quad h j := by
  unfold resultant slopeX slopeY offsetX offsetY axis quad
  ring

theorem cross (v w h j s t : K) :
    formX v w h j t*formY v w h j s-formX v w h j s*formY v w h j t =
      resultant v w h j*(t-s) := by
  unfold formX formY resultant
  ring

theorem eliminate (v w h j T : K) :
    slopeX v w h j*formY v w h j T-slopeY v w h j*formX v w h j T =
      resultant v w h j := by
  unfold formX formY resultant
  ring

theorem content_dvd (v w h j T : ℤ) :
    (Int.gcd (formX v w h j T) (formY v w h j T) : ℤ) ∣ resultant v w h j := by
  rw [←eliminate v w h j T]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)

/-- A Bézout change of the two equations retains the exact translation
congruence, and divides the constant resultant by the slope gcd. -/
theorem exact_content {s a b B D T u v : ℤ} (h : u*a+v*b=1) :
    Int.gcd (s*a*T+B) (s*b*T+D) = Int.gcd (s*T+u*B+v*D) (a*D-b*B) := by
  let x := s*a*T+B
  let y := s*b*T+D
  let f := s*T+u*B+v*D
  let r := a*D-b*B
  have f_eq : f=u*x+v*y := by
    dsimp [f,x,y]
    linear_combination -(s*T)*h
  have r_eq : r=a*y-b*x := by dsimp [r,x,y]; ring
  have x_eq : x=a*f-v*r := by
    dsimp [x,f,r]
    linear_combination -B*h
  have y_eq : y=b*f+u*r := by
    dsimp [y,f,r]
    linear_combination -D*h
  change Int.gcd x y = Int.gcd f r
  apply Nat.dvd_antisymm
  · apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_coe_gcd
    · rw [f_eq]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    · rw [r_eq]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
  · apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_coe_gcd
    · rw [x_eq]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    · rw [y_eq]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)

/-- Removing one common axis content from each form leaves this resultant. -/
theorem normalized (V H v w h j T : K) :
    formX (V*v) (V*w) (H*h) (H*j) T =
      (V*H)*(slopeX v w h j*T+H*h*j*(w-v)+V*v*w*(j-h)) ∧
    formY (V*v) (V*w) (H*h) (H*j) T =
      (V*H)*(slopeY v w h j*T+j*w*(H*h+V*v)) ∧
    resultant (V*v) (V*w) (H*h) (H*j) =
      (V*H)^2*(H*axis h j*quad v w+V*axis v w*quad h j) := by
  rw [resultant_factor]
  unfold formX formY slopeX slopeY offsetX offsetY axis quad
  constructor
  · ring
  constructor <;> ring

end Formulas

/-- At a prime of just one primitive axis, independent of the translation,
the two unscaled forms cannot vanish simultaneously. -/
theorem one_axis_separates {F : Type*} [Field F] {v w h j T : F}
    (hv : v≠0 ∨ w≠0) (vzero : axis v w=0) (hn : axis h j≠0) :
    formX v w h j T ≠ 0 ∨ formY v w h j T ≠ 0 := by
  have q : quad v w≠0 := by
    unfold axis at vzero
    rcases mul_eq_zero.mp vzero with hvw|he
    · rcases mul_eq_zero.mp hvw with vz|wz
      · rcases hv with a|b
        · exact False.elim (a vz)
        · simpa [quad,vz] using pow_ne_zero 2 b
      · rcases hv with a|b
        · simpa [quad,wz] using pow_ne_zero 2 (neg_ne_zero.mpr a)
        · exact False.elim (b wz)
    · have eq := sub_eq_zero.mp he
      have vn : v≠0 := hv.elim id fun wn => by simpa [eq] using wn
      simpa [quad,eq] using mul_ne_zero vn vn
  have r : resultant v w h j≠0 := by rw [resultant_factor,vzero,zero_mul,add_zero]; exact mul_ne_zero hn q
  by_contra! contra
  have e := eliminate v w h j T
  rw [contra.1,contra.2,mul_zero,mul_zero,sub_zero] at e
  exact r e.symm

section Ordered

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

theorem resultant_pos {v w h j : K} (vp : 0<v) (vw : v<w) (hp : 0<h) (hj : h<j) :
    0 < resultant v w h j := by
  have up := sub_pos.mpr vw
  have kp := sub_pos.mpr hj
  have wp := vp.trans vw
  have jp := hp.trans hj
  rw [resultant_factor]
  unfold axis quad
  positivity

theorem slopeX_pos {v w h j : K} (vp : 0<v) (vw : v<w) (hp : 0<h) (hj : h<j) :
    0 < slopeX v w h j := by
  have e : slopeX v w h j=w*(j-h)+h*(w-v) := by unfold slopeX; ring
  rw [e]
  exact add_pos (mul_pos (vp.trans vw) (sub_pos.mpr hj)) (mul_pos hp (sub_pos.mpr vw))

theorem formY_pos {v w h j T : K} (vp : 0<v) (vw : v<w) (hp : 0<h) (hj : h<j) (tp : 0≤T) :
    0 < formY v w h j T := by
  have up := sub_pos.mpr vw
  have wp := vp.trans vw
  have jp := hp.trans hj
  unfold formY slopeY offsetY
  positivity

end Ordered

/-- The projective ratio of the physical differences strictly increases under translation. -/
theorem ratio_strict {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {v w h j : K} (vp : 0<v) (vw : v<w) (hp : 0<h) (hj : h<j) :
    StrictMonoOn (fun T => formX v w h j T / formY v w h j T) (Set.Ici 0) := by
  intro s hs t ht st
  apply (div_lt_div_iff₀ (formY_pos vp vw hp hj hs) (formY_pos vp vw hp hj ht)).mpr
  apply sub_pos.mp
  rw [cross]
  exact mul_pos (resultant_pos vp vw hp hj) (sub_pos.mpr st)

/-- Explicit inversion of the ratio on any field where its two denominators are nonzero. -/
theorem recover_translation {K : Type*} [Field K] {v w h j T r : K}
    (hy : formY v w h j T ≠ 0) (hn : slopeX v w h j-r*slopeY v w h j ≠ 0)
    (hr : formX v w h j T/formY v w h j T=r) :
    T=(r*offsetY v w h j-offsetX v w h j)/(slopeX v w h j-r*slopeY v w h j) := by
  apply (eq_div_iff hn).mpr
  have e := (div_eq_iff hy).mp hr
  unfold formX formY at e
  linear_combination e

theorem span_height {v w h j T : ℤ} (vp : 0<v) (vw : v<w) (hp : 0<h) (hj : h<j)
    (tp : 0≤T) :
    4*(axis v w*axis h j)*T^2 ≤ (v*j)*formX v w h j T^2 ∧
    4*(axis v w*axis h j)*T^2 ≤ (w*(j-h))*formY v w h j T^2 := by
  have up := sub_pos.mpr vw
  have kp := sub_pos.mpr hj
  have wp := vp.trans vw
  have jp := hp.trans hj
  have ax : 0 < slopeX v w h j := slopeX_pos vp vw hp hj
  have ay : 0 < slopeY v w h j := by unfold slopeY; positivity
  have sx : slopeX v w h j=w*(j-h)+h*(w-v) := by unfold slopeX; ring
  have qx : 4*(w*(j-h))*(h*(w-v)) ≤ slopeX v w h j ^2 := by
    rw [sx]
    nlinarith only [sq_nonneg (w*(j-h)-h*(w-v))]
  have qy : 4*(h*(w-v))*(j*v) ≤ slopeY v w h j ^2 := by
    unfold slopeY
    nlinarith only [sq_nonneg (h*(w-v)-j*v)]
  have bx : slopeX v w h j*T ≤ formX v w h j T := by
    unfold formX
    have q : 0 ≤ offsetX v w h j := by unfold offsetX; positivity
    omega
  have by' : slopeY v w h j*T ≤ formY v w h j T := by
    unfold formY
    have q : 0 ≤ offsetY v w h j := by unfold offsetY; positivity
    omega
  have xx := pow_le_pow_left₀ (mul_nonneg ax.le tp) bx 2
  have yy := pow_le_pow_left₀ (mul_nonneg ay.le tp) by' 2
  constructor
  · calc
      _ = (v*j)*(4*(w*(j-h))*(h*(w-v))*T^2) := by unfold axis; ring
      _ ≤ (v*j)*(slopeX v w h j^2*T^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right qx (sq_nonneg T)) (by positivity)
      _ ≤ _ := by rw [←mul_pow]; exact mul_le_mul_of_nonneg_left xx (by positivity)
  · calc
      _ = (w*(j-h))*(4*(h*(w-v))*(j*v)*T^2) := by unfold axis; ring
      _ ≤ (w*(j-h))*(slopeY v w h j^2*T^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right qy (sq_nonneg T)) (by positivity)
      _ ≤ _ := by rw [←mul_pow]; exact mul_le_mul_of_nonneg_left yy (by positivity)

private theorem denom_le_credit {D d : ℤ} (Dp : 0<D) (dn : d≠0) :
    d^2 ≤ (4*D)*((WholeSquareSpectralDenominator.parameter D d).den : ℤ) := by
  let e := (WholeSquareSpectralDenominator.parameter D d).den
  let G := Int.gcd (-4*D) (d^2)
  have eq : e*G=(d^2).natAbs := by
    change (WholeSquareSpectralDenominator.parameter D d).den*G=(d^2).natAbs
    rw [WholeSquareSpectralDenominator.denominator dn,Int.gcd_comm (d^2) (-4*D)]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ng : (-4*D).natAbs=(4*D).natAbs := by
    rw [show -4*D=-(4*D) by ring,Int.natAbs_neg]
  have hg : G ≤ (4*D).natAbs := by
    rw [←ng]
    apply Nat.le_of_dvd _ (Nat.gcd_dvd_left _ _)
    rw [ng]
    exact Int.natAbs_pos.mpr (by positivity : 0<4*D).ne'
  have le : (d^2).natAbs ≤ (4*D).natAbs*e := by
    rw [←eq,mul_comm (4*D).natAbs]
    exact Nat.mul_le_mul_left e hg
  have cast : ((d^2).natAbs:ℤ) ≤ ((4*D).natAbs:ℤ)*(e:ℤ) := by exact_mod_cast le
  simpa only [e,Int.natAbs_of_nonneg (sq_nonneg d), Int.natAbs_of_nonneg
    (by positivity : 0≤4*D)] using cast

/-- Every additive grid satisfies the width bound with each actual reduced
spectral denominator. No shape or support needs to be bounded in advance. -/
theorem height_from_denominators {v w h j T : ℤ}
    (vp : 0<v) (vw : v<w) (hp : 0<h) (hj : h<j) (tp : 0≤T) :
    let Δ := axis v w*axis h j
    let den := WholeSquareSpectralDenominator.parameter Δ
    T^2 ≤ (v*j)*((den (formX v w h j T)).den : ℤ) ∧
    T^2 ≤ (w*(j-h))*((den (formY v w h j T)).den : ℤ) := by
  dsimp only
  let Δ := axis v w*axis h j
  have up := sub_pos.mpr vw
  have kp := sub_pos.mpr hj
  have wp := vp.trans vw
  have jp := hp.trans hj
  have Dp : 0<Δ := by unfold Δ axis; positivity
  have xp : 0<formX v w h j T := by
    have a := slopeX_pos vp vw hp hj
    unfold formX offsetX
    positivity
  have yp := formY_pos vp vw hp hj tp
  obtain ⟨lx,ly⟩ := span_height vp vw hp hj tp
  have hx := lx.trans (mul_le_mul_of_nonneg_left (denom_le_credit Dp xp.ne') (by positivity : 0≤v*j))
  have hy := ly.trans (mul_le_mul_of_nonneg_left (denom_le_credit Dp yp.ne') (by positivity : 0≤w*(j-h)))
  have cp : 0<4*Δ := by positivity
  constructor
  · apply le_of_mul_le_mul_left ?_ cp
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hx
  · apply le_of_mul_le_mul_left ?_ cp
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hy

/-- The form labels agree with the physical odd scores, with no primitivity assumption. -/
theorem physical_forms {g : Grid ℤ} (hg : SortedRootGrid g) :
    let T := g 0 0^3
    let v := g 1 0^3-T
    let w := g 2 0^3-T
    let h := g 0 1^3-T
    let j := g 0 2^3-T
    z g^3-x g^3=formX v w h j T ∧ z g^3-y g^3=formY v w h j T := by
  have cell (i j : Fin 3) : (g i j)^3=(g i 0)^3+(g 0 j)^3-(g 0 0)^3 := by
    linarith only [hg.2.2.2.2 i j]
  dsimp [x,y,z,formX,formY,slopeX,slopeY,offsetX,offsetY]
  constructor <;> simp only [mul_pow] <;> rw [cell 1 1]
  · rw [cell 2 2]
    ring
  · rw [cell 1 2,cell 2 1]
    ring

private theorem score_eval {R : Type*} [CommRing R] {a b c x y z I : R}
    (hs : a^3+b^3+c^3=x^3+y^3+z^3)
    (hp : a^3*b^3*c^3=x^3*y^3*z^3)
    (hd : a^3*b^3+a^3*c^3+b^3*c^3-(x^3*y^3+x^3*z^3+y^3*z^3)=I) :
    (a^3-x^3)*(a^3-y^3)*(a^3-z^3)= -I*a^3 := by
  linear_combination a^6*hs-a^3*hd+hp

private theorem cube_from_eval {R : Type*} [CommRing R] {a Z I : R}
    (he : (Z-a^3)^3=I*a^3) (ha : IsUnit a) : ∃ r : R, r^3=I := by
  obtain ⟨u, rfl⟩ := ha
  refine ⟨(Z-(u:R)^3)*((u⁻¹ : Rˣ):R),?_⟩
  rw [mul_pow,he,mul_assoc,←mul_pow]
  simp

/-- At any modulus of joint collision, the six score equations force the gap
product to be a cube modulo the modulus if an even score is a unit. -/
theorem cube_mod_of_collision {R : Type*} [CommRing R] {a b c x y z I : R}
    (hs : a^3+b^3+c^3=x^3+y^3+z^3)
    (hp : a^3*b^3*c^3=x^3*y^3*z^3)
    (hd : a^3*b^3+a^3*c^3+b^3*c^3-(x^3*y^3+x^3*z^3+y^3*z^3)=I)
    (hx : x^3=z^3) (hy : y^3=z^3)
    (hunit : IsUnit a ∨ IsUnit b ∨ IsUnit c) : ∃ r : R, r^3=I := by
  have ea := score_eval hs hp hd
  have eb := score_eval (a:=b) (b:=a) (c:=c) (x:=x) (y:=y) (z:=z) (I:=I)
    (by linear_combination hs) (by linear_combination hp) (by linear_combination hd)
  have ec := score_eval (a:=c) (b:=a) (c:=b) (x:=x) (y:=y) (z:=z) (I:=I)
    (by linear_combination hs) (by linear_combination hp) (by linear_combination hd)
  rw [hx,hy] at ea eb ec
  rcases hunit with ha|hb|hc
  · exact cube_from_eval (a:=a) (Z:=z^3) (by linear_combination -ea) ha
  · exact cube_from_eval (a:=b) (Z:=z^3) (by linear_combination -eb) hb
  · exact cube_from_eval (a:=c) (Z:=z^3) (by linear_combination -ec) hc

theorem unit_of_collision {R : Type*} [Field R] {a b c x y z I : R}
    (hp : a^3*b^3*c^3=x^3*y^3*z^3)
    (hd : a^3*b^3+a^3*c^3+b^3*c^3-(x^3*y^3+x^3*z^3+y^3*z^3)=I)
    (hx : x^3=z^3) (hy : y^3=z^3) (hI : I≠0) :
    IsUnit a ∨ IsUnit b ∨ IsUnit c := by
  by_contra! h
  obtain ⟨ha,hb,hc⟩ := h
  have az : a=0 := not_ne_iff.mp fun hn => ha (isUnit_iff_ne_zero.mpr hn)
  have bz : b=0 := not_ne_iff.mp fun hn => hb (isUnit_iff_ne_zero.mpr hn)
  have cz : c=0 := not_ne_iff.mp fun hn => hc (isUnit_iff_ne_zero.mpr hn)
  rw [az,bz,cz,hx,hy] at hp hd
  have zz : z^3=0 := by
    by_contra nz
    have nn := mul_ne_zero (mul_ne_zero nz nz) nz
    exact nn (by simpa using hp.symm)
  exact hI (by simpa [zz] using hd.symm)

private theorem physical_score_equations {g : Grid ℤ} (hg : g∈candidates) :
    (a g)^3+(b g)^3+(c g)^3=(x g)^3+(y g)^3+(z g)^3 ∧
    (a g)^3*(b g)^3*(c g)^3=(x g)^3*(y g)^3*(z g)^3 ∧
    (a g)^3*(b g)^3+(a g)^3*(c g)^3+(b g)^3*(c g)^3-
      ((x g)^3*(y g)^3+(x g)^3*(z g)^3+(y g)^3*(z g)^3)=SixGaps.gapProduct g := by
  refine ⟨cube_balance hg.1, ?_, ?_⟩
  · have eq : a g*b g*c g=x g*y g*z g := by exact_mod_cast WholeSquareTieTorus.grid_prod g
    simpa only [←mul_pow] using congrArg (fun t : ℤ => t^3) eq
  · have hd := WholeSquareTieTorus.grid_disc hg
    change (a g:ℚ)^3*(b g:ℚ)^3+(a g:ℚ)^3*(c g:ℚ)^3+(b g:ℚ)^3*(c g:ℚ)^3-
      ((x g:ℚ)^3*(y g:ℚ)^3+(x g:ℚ)^3*(z g:ℚ)^3+(y g:ℚ)^3*(z g:ℚ)^3)=_ at hd
    exact_mod_cast hd

theorem physical_cube_mod {g : Grid ℤ} (hg : g∈candidates) (m : ℕ)
    (hx : (m:ℤ) ∣ z g^3-x g^3) (hy : (m:ℤ) ∣ z g^3-y g^3)
    (hu : IsUnit (a g : ZMod m) ∨ IsUnit (b g : ZMod m) ∨ IsUnit (c g : ZMod m)) :
    ∃ r : ZMod m, r^3=(SixGaps.gapProduct g : ZMod m) := by
  obtain ⟨hs,hp,hd⟩ := physical_score_equations hg
  have xcast := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr hx
  have ycast := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr hy
  push_cast at xcast ycast
  apply cube_mod_of_collision _ _ _ xcast ycast hu
  · simpa only [Int.cast_add,Int.cast_pow] using congrArg (fun n : ℤ => (n : ZMod m)) hs
  · simpa only [Int.cast_mul,Int.cast_pow] using congrArg (fun n : ℤ => (n : ZMod m)) hp
  · simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow] using
      congrArg (fun n : ℤ => (n : ZMod m)) hd

/-- Every common prime outside the gap product sees that product as a cube. -/
theorem physical_cube_prime {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} [Fact p.Prime]
    (hx : (p:ℤ) ∣ z g^3-x g^3) (hy : (p:ℤ) ∣ z g^3-y g^3)
    (hn : ¬ (p:ℤ) ∣ SixGaps.gapProduct g) :
    ∃ r : ZMod p, r^3=(SixGaps.gapProduct g : ZMod p) := by
  obtain ⟨_,hp,hd⟩ := physical_score_equations hg
  have xcast := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr hx
  have ycast := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr hy
  push_cast at xcast ycast
  apply physical_cube_mod hg p hx hy
  apply unit_of_collision _ _ xcast ycast
    (fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
  · simpa only [Int.cast_mul,Int.cast_pow] using congrArg (fun n : ℤ => (n : ZMod p)) hp
  · simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow] using
      congrArg (fun n : ℤ => (n : ZMod p)) hd

private theorem even_eval {g : Grid ℤ} (hg : g∈candidates) :
    ∀ s ∈ ({a g,b g,c g} : Finset ℤ),
      (s^3-x g^3)*(s^3-y g^3)*(s^3-z g^3)= -SixGaps.gapProduct g*s^3 := by
  obtain ⟨hs,hp,hd⟩ := physical_score_equations hg
  intro s h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact score_eval hs hp hd
  · exact score_eval (b:=a g) (c:=c g)
      (by linear_combination hs) (by linear_combination hp) (by linear_combination hd)
  · exact score_eval (b:=a g) (c:=b g)
      (by linear_combination hs) (by linear_combination hp) (by linear_combination hd)

private theorem power_cube_cancels {p k : ℕ} [Fact p.Prime] {d : ℤ}
    (h : (p:ℤ)^(3*k+1) ∣ d^3) : (p:ℤ)^(k+1) ∣ d := by
  by_cases dz : d=0
  · simp [dz]
  have vz : d^3≠0 := pow_ne_zero _ dz
  have deep := ((padicValInt_dvd_iff (p:=p) (3*k+1) (d^3)).mp h).resolve_left vz
  rw [show d^3=(d*d)*d by ring,padicValInt.mul (mul_ne_zero dz dz) dz,
    padicValInt.mul dz dz] at deep
  exact (padicValInt_dvd_iff (p:=p) (k+1) d).mpr (Or.inr (by omega))

private theorem all_even_share {p k : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : g∈candidates)
    (hx : (p:ℤ)^(3*k+1) ∣ z g^3-x g^3)
    (hy : (p:ℤ)^(3*k+1) ∣ z g^3-y g^3)
    (hD : (p:ℤ)^(3*k+1) ∣ SixGaps.gapProduct g) :
    ∀ s ∈ ({a g,b g,c g} : Finset ℤ), (p:ℤ)^(k+1) ∣ s^3-z g^3 := by
  let m := p^(3*k+1)
  have xm : (m:ℤ) ∣ z g^3-x g^3 := by simpa [m] using hx
  have ym : (m:ℤ) ∣ z g^3-y g^3 := by simpa [m] using hy
  have dm : (m:ℤ) ∣ SixGaps.gapProduct g := by simpa [m] using hD
  have ex := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr xm
  have ey := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr ym
  have ed := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dm
  push_cast at ex ey
  intro s hs
  apply power_cube_cancels (p:=p)
  have eq := congrArg (fun n : ℤ => (n : ZMod m)) (even_eval hg s hs)
  push_cast at eq
  rw [ex,ey,ed] at eq
  have cl : (m:ℤ) ∣ (s^3-z g^3)^3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    linear_combination eq
  simpa [m] using cl

open WholeSquareFaceNormCofactor (diag anti vertical horizontal cof faceNorm cof_norm)
open WholeSquareCubicSlopeDet (three_cases next_zero next_one next_two prev_zero prev_one prev_two)

/-- If the two safe differences and the gap product reach depth 3k+1,
every mixed gap times its pivot cube reaches depth k+1. -/
theorem pivot_power_of_collision {p k : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : g∈candidates)
    (hx : (p:ℤ)^(3*k+1) ∣ z g^3-x g^3)
    (hy : (p:ℤ)^(3*k+1) ∣ z g^3-y g^3)
    (hD : (p:ℤ)^(3*k+1) ∣ SixGaps.gapProduct g) :
    ∀ i j, (p:ℤ)^(k+1) ∣ g i j^3*(vertical g i*horizontal g j) := by
  have hpow : (k+1)≤3*k+1 := by omega
  have xx := (pow_dvd_pow (p:ℤ) hpow).trans hx
  have yy := (pow_dvd_pow (p:ℤ) hpow).trans hy
  have all := all_even_share hg hx hy hD
  have aa := all (a g) (by simp)
  have bb := all (b g) (by simp)
  have cc := all (c g) (by simp)
  have join {s r : ℤ} (hs : (p:ℤ)^(k+1) ∣ s^3-z g^3)
      (hr : (p:ℤ)^(k+1) ∣ z g^3-r^3) : (p:ℤ)^(k+1) ∣ s^3-r^3 := by
    rw [show s^3-r^3=(s^3-z g^3)+(z g^3-r^3) by ring]
    exact dvd_add hs hr
  have ax := join aa xx
  have ay := join aa yy
  have bx := join bb xx
  have by' := join bb yy
  have cx := join cc xx
  have cy := join cc yy
  intro i j
  have muldiv : (p:ℤ)^(k+1) ∣ g i j^3*((diag g i j)^3-(anti g i j)^3) := by
    simp only [a,b,c,x,y,z,WholeSquareCanonicalCyclic.cycle,WholeSquareCanonicalCyclic.trGrid,
      mul_pow,mul_left_comm,mul_comm,mul_assoc] at ax ay aa bx by' bb cx cy cc
    rcases three_cases i with rfl|rfl|rfl <;> rcases three_cases j with rfl|rfl|rfl <;>
      simp only [diag,anti,next_zero,next_one,next_two,prev_zero,prev_one,prev_two,
        mul_sub,mul_pow,mul_left_comm,mul_comm,mul_assoc] <;>
      first | assumption | (convert ax using 1; ring)
  have face : (diag g i j)^3-(anti g i j)^3=-(vertical g i*horizontal g j) := by
    rw [←cof_norm hg.1 i j]
    unfold cof faceNorm WholeSquareUncreditedGapNorm.quad
    ring
  rwa [face,mul_neg,dvd_neg] at muldiv

theorem mixed_power_of_collision {p k : ℕ} [hp : Fact p.Prime] {g : Grid ℤ} (hg : g∈candidates)
    (hx : (p:ℤ)^(3*k+1) ∣ z g^3-x g^3)
    (hy : (p:ℤ)^(3*k+1) ∣ z g^3-y g^3)
    (hD : (p:ℤ)^(3*k+1) ∣ SixGaps.gapProduct g)
    {i j : Fin 3} (unit : ¬ (p:ℤ) ∣ g i j) :
    (p:ℤ)^(k+1) ∣ vertical g i*horizontal g j := by
  have cp : IsCoprime (p:ℤ) (g i j) :=
    ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd).mpr unit
  have cp' : IsCoprime ((p:ℤ)^(k+1)) (g i j^3) := cp.pow_left.pow_right
  exact cp'.dvd_of_dvd_mul_left (pivot_power_of_collision hg hx hy hD i j)

#print axioms resultant_factor
#print axioms cross
#print axioms eliminate
#print axioms content_dvd
#print axioms exact_content
#print axioms normalized
#print axioms one_axis_separates
#print axioms resultant_pos
#print axioms ratio_strict
#print axioms recover_translation
#print axioms span_height
#print axioms height_from_denominators
#print axioms physical_forms
#print axioms cube_mod_of_collision
#print axioms unit_of_collision
#print axioms physical_cube_mod
#print axioms physical_cube_prime
#print axioms pivot_power_of_collision
#print axioms mixed_power_of_collision

end OMA.SemiMagicCubes.WholeSquareSpectralResultant
