import WholeSquareShallowMixed
import WholeSquareSecantArea
import WholeSquareWeightedSpan
import WholeSquareMixedDivisors

/-! Effective cubic height in the sum of the four adjacent mixed root differences. -/
namespace OMA.SemiMagicCubes.WholeSquareCubicMixedHeight

open ResearchClaims WholeSquareMixedHeight WholeSquareMixedMinor

private theorem short_side {a Z s t S K : ℤ} (deep : 3*a < 2*Z) (eq : a+s+t=Z+S)
    (sp : 0 < s) (st : s ≤ t) (outerP : 0 < S) (zp : 0 < Z) (kp : 0 < K)
    (area : s*t < S*(Z+S)) (secant : 12*Z^2 < (a+s)*s^3)
    (relative : 4*a*K ≤ 31*S^2*s) (cap : 4*K ≤ S^2) :
    Z^2*K < 864*S^6 := by
  have large : Z+S < 6*t := by omega
  have small : s < 6*S := by
    apply lt_of_mul_lt_mul_right _ (add_pos zp outerP).le
    linarith only [mul_lt_mul_of_pos_left large sp,area]
  have span : 4*(a+s)*K ≤ 32*S^2*s := by
    linarith only [relative,mul_le_mul_of_nonneg_right cap sp.le]
  have p := mul_le_mul_of_nonneg_right span (pow_nonneg sp.le 3)
  have ss := pow_le_pow_left₀ sp.le small.le 4
  have q := mul_le_mul_of_nonneg_left ss (by positivity : 0 ≤ 32*S^2)
  nlinarith only [mul_lt_mul_of_pos_right secant kp,p,q]

/-- For well-separated extreme roots the stronger constant uses an integer secant area. -/
theorem deep {g : Grid ℤ} (hg : SortedRootGrid g) (sep : 3*g 0 0 < 2*g 2 2) :
    (g 2 2)^2*minor g < 864*(outer g)^6 := by
  let a := g 0 0
  let b := g 0 2
  let c := g 2 0
  let Z := g 2 2
  let S := outer g
  let K := minor g
  have ab : a < b := hg.2.2.1 0 (show (0:Fin 3)<2 by decide)
  have ac : a < c := hg.2.2.2.1 0 (show (0:Fin 3)<2 by decide)
  have cZ : c < Z := hg.2.2.1 2 (show (0:Fin 3)<2 by decide)
  have cub : a^3+Z^3=b^3+c^3 := by linarith only [AxialSearch.rectangle hg 0 2 0 2]
  have area : (b-a)*(c-a) < S*(Z+S) := by
    have eq : S=b+c-a-Z := rfl
    simpa only [eq,show Z+(b+c-a-Z)=b+c-a by ring] using
      area_upper (show 0<a from hg.2.1 0 0) ab ac cZ cub
  have sum : a+(b-a)+(c-a)=Z+S := by dsimp [a,b,c,Z,S,outer]; ring
  have sp : 0 < S := lt_of_lt_of_le (by decide : (0:ℤ)<24) (SpreadHeight.outer_mixed_at_least_24 hg)
  have kp := minor_pos_int hg
  have rel := WholeSquareWeightedSpan.relative hg
  change 4*a*K ≤ 31*S^2*min (b-a) (c-a) at rel
  have cap := WholeSquareWeightedSpan.minor_le hg
  rcases le_total (b-a) (c-a) with order | order
  · rw [min_eq_left order] at rel
    apply short_side sep sum (sub_pos.mpr ab) order sp (hg.2.1 2 2) kp area _ rel cap
    change 12*Z^2 < (a+(b-a))*(b-a)^3
    rw [show a+(b-a)=b by ring]
    exact WholeSquareSecantArea.horizontal hg
  · rw [min_eq_right order] at rel
    apply short_side sep (by linarith only [sum] : a+(c-a)+(b-a)=Z+S)
      (sub_pos.mpr ac) order sp (hg.2.1 2 2) kp (by simpa only [mul_comm (c-a) (b-a)] using area) _ rel cap
    change 12*Z^2 < (a+(c-a))*(c-a)^3
    rw [show a+(c-a)=c by ring]
    exact WholeSquareSecantArea.vertical hg

/-- This retains the full arithmetic divisor of the mixed minor in the height bound. -/
theorem weighted {g : Grid ℤ} (hg : SortedRootGrid g) :
    36*(g 2 2)^2*minor g < 1460^2*(outer g)^6 := by
  have sp : 0 < outer g := lt_of_lt_of_le (by decide : (0:ℤ)<24) (SpreadHeight.outer_mixed_at_least_24 hg)
  by_cases shallow : 2*g 2 2 ≤ 3*g 0 0
  · have h := WholeSquareShallowMixed.height_strong hg shallow
    have low := (WholeSquareMixedDivisors.normalized_minor hg).2
    have p : 0 ≤ g 2 2 * minor g := mul_nonneg (hg.2.1 2 2).le (minor_pos_int hg).le
    have sq := pow_lt_pow_left₀ h p (by decide : 2 ≠ 0)
    have factor := mul_le_mul_of_nonneg_right low
      (mul_nonneg (sq_nonneg (g 2 2)) (minor_pos_int hg).le)
    nlinarith only [sq,factor]
  · have h := deep hg (by omega)
    nlinarith only [h,pow_pos sp 6]

/-- Every sorted integer cube grid lies in the box 9Z < 365 S³. -/
theorem height {g : Grid ℤ} (hg : SortedRootGrid g) :
    9*g 2 2 < 365*(outer g)^3 := by
  have low := (WholeSquareMixedDivisors.normalized_minor hg).2
  have z := hg.2.1 2 2
  have sp : 0 < outer g := lt_of_lt_of_le (by decide : (0:ℤ)<24) (SpreadHeight.outer_mixed_at_least_24 hg)
  have sq : (9*g 2 2)^2 < (365*(outer g)^3)^2 := by
    nlinarith only [weighted hg,mul_le_mul_of_nonneg_right low (sq_nonneg (g 2 2))]
  by_contra! h
  exact sq.not_ge (pow_le_pow_left₀ (by positivity) h 2)

/-- Any bound C on S³ / Z short of 9/365 already excludes the grid. For the
height itself it suffices to bound S⁶ relative to Z times any positive minor divisor. -/
theorem height_of_divisor {g : Grid ℤ} (hg : SortedRootGrid g) {d C : ℤ} (dp : 0 < d)
    (dv : d ∣ minor g) (saving : (outer g)^6 ≤ C*(g 2 2)*d) :
    36*g 2 2 < 1460^2*C := by
  have zp := hg.2.1 2 2
  have le := Int.le_of_dvd (minor_pos_int hg) dv
  have low := mul_le_mul_of_nonneg_left le (by positivity : 0≤36*(g 2 2)^2)
  have high := mul_le_mul_of_nonneg_left saving (by decide : (0:ℤ)≤1460^2)
  apply lt_of_mul_lt_mul_right _ (mul_pos zp dp).le
  linarith only [low,weighted hg,high]

/-- Every fixed subcubic power saving in the outside mixed difference gives an
explicit height bound. The parameter n includes n=0 for bounded S. -/
theorem height_of_power_saving {g : Grid ℤ} (hg : SortedRootGrid g) (n : ℕ) {C : ℤ}
    (saving : ((outer g)^3)^(n+1) ≤ C*(g 2 2)^n) :
    9^(n+1)*(g 2 2) < 365^(n+1)*C := by
  have zp := hg.2.1 2 2
  have h := pow_lt_pow_left₀ (height hg) (show 0 ≤ 9*g 2 2 by positivity)
    (show n+1 ≠ 0 by omega)
  rw [mul_pow,mul_pow,pow_succ (g 2 2) n] at h
  apply lt_of_mul_lt_mul_right _ (pow_nonneg zp.le n)
  calc
    (9^(n+1)*(g 2 2))*(g 2 2)^n < 365^(n+1)*((outer g)^3)^(n+1) := by
      simpa only [mul_assoc,mul_comm (g 2 2) ((g 2 2)^n)] using h
    _ ≤ 365^(n+1)*(C*(g 2 2)^n) := mul_le_mul_of_nonneg_left saving (by positivity)
    _ = _ := by ring

#print axioms deep
#print axioms weighted
#print axioms height
#print axioms height_of_divisor
#print axioms height_of_power_saving

end OMA.SemiMagicCubes.WholeSquareCubicMixedHeight
