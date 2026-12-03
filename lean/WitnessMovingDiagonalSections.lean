import WitnessDiagonalRatios
import WitnessCommonProduct

/-! Ninth roots forced by linear sections of the moving diagonal-sum quotient. -/

namespace OMA.WitnessMovingDiagonalSections

open OMA.WitnessCommonProduct (sqrt? sqrt_of_square)

def quotient (t k : ℚ) : ℚ :=
  (k^3+72*k^2+270*k+216)*t^3-3*k^3*t^2-(21*k^3+72*k^2+54*k)*t-k^3

def scaledNinth (t μ b k : ℚ) : ℚ :=
  (3*μ*t-(2*μ^3+1)*b)^3+(3*μ*t+(2*μ^3+1)*b)^3-(k*(1-t))^3

theorem quotient_identity {t μ b k : ℚ} (hk : k=μ^3-1) (hc : 3*t^2-3*μ*b^2=k) :
    scaledNinth t μ b k=quotient t k := by
  have hμ : μ^3=k+1 := by linarith
  calc
    scaledNinth t μ b k =
        54*μ^3*t^3+6*t*(2*μ^3+1)^2*(3*t^2-k)-(k*(1-t))^3 := by
      unfold scaledNinth
      linear_combination -6*t*(2*μ^3+1)^2*hc
    _ = quotient t k := by rw [hμ]; unfold quotient; ring

theorem quotient_degenerations (t k : ℚ) :
    quotient t 0=(6*t)^3 ∧ quotient 0 k=(-k)^3 := by
  unfold quotient
  constructor <;> ring

def secantSlope (t : ℚ) : ℚ := (5*t^2-1)/(2*t)
def tangentDen (t : ℚ) : ℚ := 117*t^6+24*t^5+93*t^4+8*t^3+15*t^2-1

theorem moving_tangent_factor {t : ℚ} (ht : t≠0) (k : ℚ) :
    (2*t)^3*((6*t+secantSlope t*k)^3-quotient t k)=
      k^2*(tangentDen t*k+36*t^2*(3*t^2+1)^2) := by
  unfold secantSlope tangentDen quotient
  field_simp [ht]
  ring

theorem moving_tangent_no_lift {t k μ b : ℚ} (ht : 0<t) (hk : 0<k) (hμ : 0<μ)
    (hc : 3*t^2-3*μ*b^2=k) (hz : (6*t+secantSlope t*k)^3=quotient t k) : False := by
  have he := moving_tangent_factor ht.ne' k
  rw [hz,sub_self,mul_zero] at he
  have he' := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 2 hk.ne')
  have hden : 0≤tangentDen t+1 := by
    unfold tangentDen
    ring_nf
    positivity
  have hmul := mul_nonneg hden hk.le
  have hl := mul_nonneg hμ.le (sq_nonneg b)
  have ht₂ : 0<t^2 := sq_pos_of_pos ht
  nlinarith only [he',hmul,hl,hc,ht₂,sq_nonneg (t^2),sq_nonneg (t^3)]

def aCoeff (t q : ℚ) : ℚ := q^3-t^3+3*t^2+21*t+1
def bCoeff (t q : ℚ) : ℚ := 18*t*(q^2+4-4*t^2)
def cCoeff (t q : ℚ) : ℚ := 54*t*(2*t*q-5*t^2+1)

theorem slope_factor (t q k : ℚ) :
    (6*t+q*k)^3-quotient t k=k*(aCoeff t q*k^2+bCoeff t q*k+cCoeff t q) := by
  unfold quotient aCoeff bCoeff cCoeff
  ring

theorem positive_linear_coeff {t : ℚ} (ht : 0<t) (ht₁ : t<1) (q : ℚ) :
    0<bCoeff t q := by
  unfold bCoeff
  have e : t^2<1 := by nlinarith [mul_pos (sub_pos.mpr ht₁) (show 0<1+t by linarith)]
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg q])

def quadraticRoots (a b c : ℚ) : List ℚ :=
  if a=0 then
    if b=0 then [] else [-c/b]
  else
    match sqrt? (b^2-4*a*c) with
    | none => []
    | some d => ([(-b-d)/(2*a),(-b+d)/(2*a)] : List ℚ).eraseDups

theorem quadratic_covered {a b c x : ℚ} (hn : a≠0 ∨ b≠0) (he : a*x^2+b*x+c=0) :
    x ∈ quadraticRoots a b c := by
  by_cases ha : a=0
  · have hb := hn.resolve_left (by simpa using ha)
    have hx : x=-c/b := by
      apply (eq_div_iff hb).mpr
      rw [ha] at he
      linarith
    simp [quadraticRoots,ha,hb,hx]
  · let d := 2*a*x+b
    have hd : d^2=b^2-4*a*c := by
      unfold d
      linear_combination 4*a*he
    have hs : sqrt? (b^2-4*a*c)=some |d| := by
      rw [←hd,←sq_abs]
      exact sqrt_of_square (abs_nonneg d)
    have e : (-b+d)/(2*a)=x := by
      apply (div_eq_iff (mul_ne_zero (by norm_num) ha)).mpr
      unfold d
      ring
    by_cases h : 0≤d
    · simp [quadraticRoots,ha,hs,abs_of_nonneg h,e]
    · simp [quadraticRoots,ha,hs,abs_of_neg (lt_of_not_ge h),sub_neg_eq_add,e]

theorem slope_covered {t q k : ℚ} (ht : 0<t) (ht₁ : t<1) (hk : k≠0)
    (hz : (6*t+q*k)^3=quotient t k) :
    k ∈ quadraticRoots (aCoeff t q) (bCoeff t q) (cCoeff t q) := by
  have he := slope_factor t q k
  rw [hz,sub_self] at he
  exact quadratic_covered (Or.inr (positive_linear_coeff ht ht₁ q).ne')
    ((mul_eq_zero.mp he.symm).resolve_left hk)

end OMA.WitnessMovingDiagonalSections

#print axioms OMA.WitnessMovingDiagonalSections.quotient_identity
#print axioms OMA.WitnessMovingDiagonalSections.quotient_degenerations
#print axioms OMA.WitnessMovingDiagonalSections.moving_tangent_factor
#print axioms OMA.WitnessMovingDiagonalSections.moving_tangent_no_lift
#print axioms OMA.WitnessMovingDiagonalSections.slope_factor
#print axioms OMA.WitnessMovingDiagonalSections.positive_linear_coeff
#print axioms OMA.WitnessMovingDiagonalSections.quadratic_covered
#print axioms OMA.WitnessMovingDiagonalSections.slope_covered
