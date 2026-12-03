import ExclusiveDiagonalReduction
import WitnessDiagonalGapMWProjectControls

/-! Reduction of the exceptional affine branches and full reduction on the Mordell gap curves. -/

namespace OMA.WitnessMovingEdgeReduction

open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (curve)

section Integral

variable {p : ℕ} [Fact p.Prime]

theorem square_integral {z : ℚ} (h : Intg p (z^2)) : Intg p z := by
  intro hz
  apply h
  simp [Rat.den_pow,hz]

/-- A zero denominator and unit numerator force the abscissa of the sum out of the affine chart. -/
theorem vertical_pole {a b d e m x u w : ℚ}
    (ha : Intg p a) (hb : Intg p b) (hx : Intg p x) (hu : Intg p u)
    (hd : Intg p d) (hd₀ : (d:ZMod p)=0) (he₁ : (e:ZMod p)≠0)
    (hs : m*d=e) (hw : a*(w+x+u)=m^2-b) :
    ¬ Intg p w := by
  intro hwi
  have hm₂ : Intg p (m^2) := by
    rw [show m^2=a*(w+x+u)+b by linear_combination -hw]
    exact intg_add (intg_mul ha (intg_add (intg_add hwi hx) hu)) hb
  have hm := square_integral hm₂
  apply he₁
  rw [← hs,cast_mul hm hd,hd₀,mul_zero]

/-- The projective representative `[x/y:1:1/y]` reduces to infinity. -/
theorem infinity_coordinates {a b c d x y : ℚ}
    (ha : Intg p a) (ha₀ : (a:ZMod p)≠0) (hb : Intg p b) (hc : Intg p c) (hd : Intg p d)
    (hx : ¬Intg p x) (h : y^2=a*x^3+b*x^2+c*x+d) :
    (Intg p (x/y) ∧ ((x/y:ℚ):ZMod p)=0) ∧ (Intg p (1/y) ∧ ((1/y:ℚ):ZMod p)=0) := by
  have x₀ : x≠0 := by rintro rfl; exact hx intg_zero
  have vx : padicValRat p x<0 := lt_of_not_ge (fun hv => hx (intg_of_val hv))
  let t : ℚ := 1/x
  have vt : 0<padicValRat p t := by
    dsimp [t]
    rw [padicValRat.div one_ne_zero x₀,padicValRat.one]
    omega
  obtain ⟨it,rt⟩ := zero_of_val vt
  let B := b*t
  let C := c*t^2
  let D := d*t^3
  let U := a+B+C+D
  have iB : Intg p B := intg_mul hb it
  have iC : Intg p C := intg_mul hc (intg_pow it 2)
  have iD : Intg p D := intg_mul hd (intg_pow it 3)
  have iU : Intg p U := intg_add (intg_add (intg_add ha iB) iC) iD
  have rB : (B:ZMod p)=0 := by dsimp [B]; rw [cast_mul hb it,rt,mul_zero]
  have rC : (C:ZMod p)=0 := by
    dsimp [C]; rw [cast_mul hc (intg_pow it 2),cast_pow it,rt]; simp
  have rD : (D:ZMod p)=0 := by
    dsimp [D]; rw [cast_mul hd (intg_pow it 3),cast_pow it,rt]; simp
  have rU : (U:ZMod p)=(a:ZMod p) := by
    dsimp only [U]
    rw [cast_add (intg_add (intg_add ha iB) iC) iD,cast_add (intg_add ha iB) iC,
      cast_add ha iB,rB,rC,rD]
    simp
  have u₀ : U≠0 := by
    intro he
    apply ha₀
    rw [← rU,he]
    simp
  have e : y^2=x^3*U := by rw [h]; dsimp [U,B,C,D,t]; field_simp [x₀]
  have y₀ : y≠0 := by
    intro he
    apply mul_ne_zero (pow_ne_zero 3 x₀) u₀
    rw [←e,he]
    norm_num
  have ev := congrArg (padicValRat p) e
  rw [padicValRat.pow,padicValRat.mul (pow_ne_zero 3 x₀) u₀,padicValRat.pow,
    val_zero iU (rU ▸ ha₀),add_zero] at ev
  push_cast at ev
  exact ⟨zero_of_val (by rw [padicValRat.div x₀ y₀]; omega),
    zero_of_val (by rw [padicValRat.div one_ne_zero y₀,padicValRat.one]; omega)⟩

end Integral

def derivativePair {R : Type*} [CommRing R] (a b c x u : R) : R :=
  a*(u^2+u*x+x^2)+b*(u+x)+c

/-- This second slope denominator applies to secants that reduce to a tangent. -/
theorem secant_other_denominator {a b c d x u y v m : ℚ} (hxu : u≠x)
    (hx : y^2=a*x^3+b*x^2+c*x+d)
    (hu : v^2=a*u^3+b*u^2+c*u+d)
    (hm : m*(u-x)=v-y) : m*(v+y)=derivativePair a b c x u := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxu)
  calc
    m*(v+y)*(u-x)=(m*(u-x))*(v+y) := by ring
    _=(v-y)*(v+y) := by rw [hm]
    _=derivativePair a b c x u*(u-x) := by
      unfold derivativePair
      linear_combination hu-hx

theorem derivative_of_coincident_reduction {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (a b c x u : R) (h : f u=f x) :
    f (derivativePair a b c x u)=3*f a*(f x)^2+2*f b*f x+f c := by
  simp only [derivativePair,map_add,map_mul,map_pow,h]
  ring

theorem tangent_slope_reduce {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (a b c x u y v m : R) (hu : f u=f x) (hv : f v=f y) (hd : 2*f y≠0)
    (hm : m*(v+y)=derivativePair a b c x u) :
    f m=(3*f a*(f x)^2+2*f b*f x+f c)/(2*f y) := by
  apply (eq_div_iff hd).2
  have H := congrArg f hm
  rw [map_mul,map_add,hv,← two_mul,derivative_of_coincident_reduction f _ _ _ _ _ hu] at H
  exact H

open OMA.WitnessFixedDiagonalGapRatio (add)
theorem identity_and_opposite (h x y : ℚ) (P : Option (ℚ × ℚ)) :
    add h none P=P ∧ add h P none=P ∧ add h (some (x,y)) (some (x,-y))=none := by
  cases P <;> simp [add]

section Gap

variable {p : ℕ} [Fact p.Prime]

def gapConstant {R : Type*} [CommRing R] (D : R) : R := -(432*D^2)

theorem gap_good {D : ℚ} (hi : Intg p D) (hD : (D:ZMod p)≠0)
    (h2 : (2:ZMod p)≠0) (h3 : (3:ZMod p)≠0) :
    Good p (gapConstant D) (gapConstant (D:ZMod p)) := by
  have h432 : Intg p (432:ℚ) := intg_ofNat 432
  have hD₂ : Intg p (D^2) := intg_pow hi 2
  refine ⟨intg_neg (intg_mul h432 hD₂),?_,h2,h3,?_⟩
  · simp only [gapConstant,Rat.cast_neg,cast_mul h432 hD₂,cast_pow hi,Rat.cast_ofNat]
  · have e : (432:ZMod p)=(2:ZMod p)^4*(3:ZMod p)^3 := by norm_num
    exact neg_ne_zero.mpr (mul_ne_zero
      (e ▸ mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) (pow_ne_zero _ hD))

/-- The imported good-reduction theorem covers all sums on each moving-edge twist. -/
noncomputable def gapReduction {D : ℚ}
    (hi : Intg p D) (hD : (D:ZMod p)≠0) (h2 : (2:ZMod p)≠0) (h3 : (3:ZMod p)≠0) :
    (curve (gapConstant D)).toAffine.Point →+
      (curve (gapConstant (D:ZMod p))).toAffine.Point :=
  redHom (gap_good hi hD h2 h3)

theorem reduce_gap_word {D : ℚ}
    (hi : Intg p D) (hD : (D:ZMod p)≠0) (h2 : (2:ZMod p)≠0) (h3 : (3:ZMod p)≠0)
    (P Q T : (curve (gapConstant D)).toAffine.Point) (n j : ℤ) :
    gapReduction hi hD h2 h3 (n•P+j•Q+T)=
      n•gapReduction hi hD h2 h3 P+j•gapReduction hi hD h2 h3 Q+gapReduction hi hD h2 h3 T := by
  simp only [map_add,map_zsmul]

end Gap
end OMA.WitnessMovingEdgeReduction

#print axioms OMA.WitnessMovingEdgeReduction.vertical_pole
#print axioms OMA.WitnessMovingEdgeReduction.infinity_coordinates
#print axioms OMA.WitnessMovingEdgeReduction.secant_other_denominator
#print axioms OMA.WitnessMovingEdgeReduction.derivative_of_coincident_reduction
#print axioms OMA.WitnessMovingEdgeReduction.tangent_slope_reduce
#print axioms OMA.WitnessMovingEdgeReduction.identity_and_opposite
#print axioms OMA.WitnessMovingEdgeReduction.gap_good
#print axioms OMA.WitnessMovingEdgeReduction.gapReduction
#print axioms OMA.WitnessMovingEdgeReduction.reduce_gap_word

