import WitnessDiagonalSumQuotientCertified
import WitnessMovingWeight
import Mathlib.Data.Real.Basic

/-! The physical component and conic chart of the R59 double cover. -/

namespace OMA.WitnessDiagonalCover

open OMA.WitnessDiagonalSumQuotient
open OMA.WitnessMovingWeight (homogeneous)
open OMA.WitnessTwistedCubic (int_cube_of_rat_cube)

def small {K : Type*} [Field K] (t b : K) : K := (5616*t-3061*b)/469
def tall {K : Type*} [Field K] (t b : K) : K := (5653*t-3042*b)/469

theorem centered_disc (x : ℚ) : 39*disc x=144*(6-x)^2-469 := by
  unfold disc product
  ring

theorem signed_roots {x b : ℚ} (hb : b^2=disc x) :
    low x ((13-b)/2)=small (6-x) b ∧ high x ((13-b)/2)=tall (6-x) b := by
  obtain ⟨hs,hc⟩ := product_lifts hb
  have hl := low_linear hs (rectangle_product hs hc)
  have e : low x ((13-b)/2)=small (6-x) b := by
    change 469*low x ((13-b)/2)=6122*((13-b)/2)-offset x at hl
    unfold small offset at *
    linarith
  refine ⟨e,?_⟩
  calc
    high x ((13-b)/2) = 12/13*(low x ((13-b)/2)+(13-b)/2)-x := by
      unfold high low
      ring
    _ = tall (6-x) b := by rw [e]; unfold small tall; ring

def positive (t b : ℝ) : Prop :=
  0<6-t ∧ 0<6+t ∧ 0<13-b ∧ 0<13+b ∧
  0<small t b ∧ 0<tall t b ∧ 0<small t (-b) ∧ 0<tall t (-b) ∧
  0<(small t b)^3+(small t (-b))^3-(6-t)^3

theorem physical_component {t b : ℝ} (hb : 0<b) (h : 39*b^2=144*t^2-469) :
    positive t b ↔ 0<t ∧ 469<144*t^2 ∧ t<6 := by
  unfold positive
  constructor
  · intro ⟨hx,_,_,_,hr,_,hc,_,_⟩
    unfold small at hr hc
    exact ⟨by linarith, by nlinarith [sq_pos_of_pos hb], by linarith⟩
  · intro ⟨ht,hd,ht₆⟩
    have ht_sq : t^2<36 := by nlinarith [mul_pos (sub_pos.mpr ht₆) (show 0<6+t by linarith)]
    have hb₁₃ : b<13 := by
      by_contra! hbad
      nlinarith [mul_nonneg (sub_nonneg.mpr hbad) (show 0≤b+13 by linarith)]
    have ht₁ : 1<t := by
      by_contra! hbad
      nlinarith [mul_nonneg (sub_nonneg.mpr hbad) (show 0≤1+t by linarith)]
    have hr : 0<5616*t-3061*b := by
      by_contra! hbad
      have hm := mul_nonneg (neg_nonneg.mpr hbad) (show 0≤5616*t+3061*b by positivity)
      nlinarith only [h, ht_sq, hm]
    have hsmall : 0<small t b := div_pos hr (by norm_num)
    have hlarge : 6-t<small t (-b) := by unfold small; linarith
    have hx : 0<6-t := by linarith
    have hc : (6-t)^3 < (small t (-b))^3 := by
      gcongr
    exact ⟨hx, by linarith, by linarith, by linarith, hsmall,
      by unfold tall; linarith, hx.trans hlarge, by unfold tall; linarith,
      by linarith [pow_pos hsmall 3]⟩

def h (m n : ℤ) : ℤ := 39*m^2-144*n^2
def j (m n : ℤ) : ℤ := -(390*m+912*n)
def num (m n : ℤ) : ℤ := 17*h m n+6*n*j m n
def den (m n : ℤ) : ℤ := 6*h m n
def chartX (m n : ℤ) : ℚ := (num m n:ℚ)/den m n
def chartB (m n : ℤ) : ℚ := (5*h m n+m*j m n:ℤ)/(h m n:ℤ)

theorem chart_disc {m n : ℤ} (hd : den m n≠0) : chartB m n^2=disc (chartX m n) := by
  have hh : (h m n:ℚ)≠0 := by
    intro he
    have hi : h m n=0 := by exact_mod_cast he
    exact hd (by simp [den,hi])
  have e : 39*chartB m n^2=144*(6-chartX m n)^2-469 := by
    unfold chartB chartX num den
    push_cast
    field_simp [hh]
    unfold h j
    push_cast
    ring
  rw [←centered_disc] at e
  linarith

theorem slope_relation {x b q : ℚ} (hx : x≠17/6) (hb : 39*b^2=144*(6-x)^2-469)
    (hq : b=5+q*(x-17/6)) :
    (39*q^2-144)*(x-17/6)=-(390*q+912) := by
  have e : (x-17/6)*((39*q^2-144)*(x-17/6)+(390*q+912))=0 := by
    rw [hq] at hb
    linear_combination hb
  have hv := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hx)
  linarith

theorem chart_covers {x b : ℚ} (hb : b^2=disc x) :
    ∃ m n : ℤ, den m n≠0 ∧ x=chartX m n ∧ b=chartB m n := by
  have hc : 39*b^2=144*(6-x)^2-469 := by rw [hb,centered_disc]
  by_cases hx : x=17/6
  · subst x
    have e : (b-5)*(b+5)=0 := by linear_combination hc / 39
    rcases mul_eq_zero.mp e with ep | en
    · have he : b=5 := by linarith
      refine ⟨-152,65,by decide,?_ ,?_⟩
      · decide +kernel
      · rw [he]; decide +kernel
    · have he : b= -5 := by linarith
      refine ⟨1,0,by decide,?_ ,?_⟩
      · decide +kernel
      · rw [he]; decide +kernel
  · let q := (b-5)/(x-17/6)
    have hq : b=5+q*(x-17/6) := by
      dsimp [q]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
      ring
    have he := slope_relation hx hc hq
    have hnz : 39*q^2-144≠0 := by
      intro hz
      rw [hz,zero_mul] at he
      have eq : q=(-152/65:ℚ) := by linarith
      rw [eq] at hz
      norm_num at hz
    let m : ℤ := q.num
    let n : ℤ := q.den
    have hn : (n:ℚ)≠0 := by dsimp [n]; exact_mod_cast q.den_nz
    have hq' : q=(m:ℚ)/n := by simpa [m,n] using (Rat.num_div_den q).symm
    have heq : (h m n:ℚ)=(n:ℚ)^2*(39*q^2-144) := by
      rw [hq']
      unfold h
      push_cast
      field_simp
    have hj : (j m n:ℚ)=(n:ℚ)*(-(390*q+912)) := by
      rw [hq']
      unfold j
      push_cast
      field_simp
    have hh : (h m n:ℚ)≠0 := by rw [heq]; exact mul_ne_zero (pow_ne_zero 2 hn) hnz
    have hm : (m:ℚ)=(n:ℚ)*q := by rw [hq']; field_simp
    refine ⟨m,n,?_ ,?_ ,?_⟩
    · unfold den
      have hi : h m n≠0 := by exact_mod_cast hh
      exact mul_ne_zero (by decide) hi
    · unfold chartX num den
      push_cast
      apply (eq_div_iff (mul_ne_zero (by norm_num) hh)).2
      rw [heq,hj,←he]
      ring
    · unfold chartB
      push_cast
      apply (eq_div_iff hh).2
      rw [heq,hj,hm,hq,←he]
      ring

def coeffs : List ℤ :=
  [867684984572635877376,2714382111092706063360,3544767597241772328960,
   2456568788034236616000,960033993888131360640,198990194078876178420,
   17198445927621702367]

def form (m n : ℤ) : ℤ := homogeneous coeffs m n

theorem form_identity (m n : ℤ) :
    27*form m n =
      305538220400832*(den m n)^3-160362631929888*num m n*(den m n)^2+
      27359898799104*(num m n)^2*den m n-1520097539437*(num m n)^3 := by
  unfold form coeffs num den h j
  norm_num [homogeneous]
  ring

theorem chart_value {m n : ℤ} (hd : den m n≠0) :
    eval (chartX m n) * (2*(h m n:ℚ))^3 = (form m n:ℚ) := by
  have he : (den m n:ℚ)≠0 := by exact_mod_cast hd
  have hi := congrArg (fun z : ℤ => (z:ℚ)) (form_identity m n)
  push_cast at hi
  have e : eval (chartX m n)*(den m n:ℚ)^3=27*(form m n:ℚ) := by
    refine Eq.trans ?_ hi.symm
    unfold eval chartX f₀ f₁ f₂ f₃
    field_simp [he]
    ring
  have hz : (den m n:ℚ)=6*(h m n:ℚ) := by exact_mod_cast (rfl : den m n=6*h m n)
  rw [hz] at e
  linear_combination e/27

theorem int_cube_of_lift {m n : ℤ} (hd : den m n≠0) {z : ℚ} (hz : z^3=eval (chartX m n)) :
    ∃ r : ℤ, form m n=r^3 := by
  have e := chart_value hd
  rw [←hz,←mul_pow] at e
  exact int_cube_of_rat_cube e.symm

end OMA.WitnessDiagonalCover

#print axioms OMA.WitnessDiagonalCover.centered_disc
#print axioms OMA.WitnessDiagonalCover.signed_roots
#print axioms OMA.WitnessDiagonalCover.physical_component
#print axioms OMA.WitnessDiagonalCover.chart_disc
#print axioms OMA.WitnessDiagonalCover.slope_relation
#print axioms OMA.WitnessDiagonalCover.chart_covers
#print axioms OMA.WitnessDiagonalCover.form_identity
#print axioms OMA.WitnessDiagonalCover.chart_value
#print axioms OMA.WitnessDiagonalCover.int_cube_of_lift
