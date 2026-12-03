import WholeSquarePivotDenominatorBalance
import WholeSquareFibreHeightControl

/-! The four selected fibres at distinct pivots, and compatibility of two
parameters that contain the same missing arm. -/
namespace OMA.SemiMagicCubes.WholeSquarePivotPairClasses

open WholeSquarePivotDenominatorBalance
open Finset

def branch : Fin 4 → ℤ := ![-4, -1, 2, 5]
def isZeroBranch (i : Fin 4) : Bool := i == 1 || i == 2

/-- Normalize the upper left entry to one after dividing by d. -/
def sample (c r : ℤ) : Grid :=
  let d := c - 1 - 3*c*r
  ![![d, c*d, c-1], ![2*d, (c+1)*d, c-1+d], ![3*d, (c+2)*d, c-1+2*d]]

theorem sample_additive (c r : ℤ) : SixGapSharpness.IsAdditive (sample c r) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sample] <;> ring

/-- One point on each selected fibre misses all 32 neighbouring fibres.
A second point on the same fibre changes each of the eight other parameters. -/
theorem private_samples : ∀ t : Fin 4,
    let F := sample 4 (branch t)
    let G := sample 5 (branch t)
    (∀ i j, F i j ≠ 0 ∧ G i j ≠ 0) ∧
    numerator F 0 0 = branch t * arms F 0 0 ∧
    numerator G 0 0 = branch t * arms G 0 0 ∧
    ∀ i j, i ≠ 0 ∨ j ≠ 0 →
      (∀ s : Fin 4, numerator F i j ≠ branch s * arms F i j) ∧
      numerator F i j * arms G i j ≠ numerator G i j * arms F i j := by
  decide +kernel

/-- With three arms fixed, the fibre at a nonzero level is a graph
in the fourth arm coordinate. -/
theorem fibre_coordinate {K : Type*} [Field K] {k r w : K} (kn : k ≠ 0) (wn : w ≠ 0)
    (eq : k*(1-1/w) = r) : k-r ≠ 0 ∧ w = k/(k-r) := by
  have e : (k-r)*w = k := by
    calc
      (k-r)*w = (k-k*(1-1/w))*w := by rw [eq]
      _ = k := by
        field_simp [wn]
        ring
  have h : k-r ≠ 0 := fun h => kn (by simpa [h] using e.symm)
  have f : k/(k-r) = w := (div_eq_iff h).mpr (by simpa [mul_comm] using e.symm)
  exact ⟨h, f.symm⟩

/-- Signed resultant of the two residuals when z is a missing arm value. -/
structure Arm where
  pivot : ℤ
  numer : ℤ
  denom : ℤ

def linearCoeff (P : Arm) (r : ℤ) := P.numer - r*P.denom
def constantCoeff (P : Arm) := P.numer * P.pivot
def residual (P : Arm) (r z : ℤ) := linearCoeff P r*z - constantCoeff P

def determinant (P Q : Arm) (r s : ℤ) :=
  linearCoeff P r * constantCoeff Q - linearCoeff Q s * constantCoeff P

def position : Fin 4 → I × I := ![(2, 0), (2, 1), (0, 2), (1, 2)]

private def armData (p x y w : ℤ) : Arm :=
  ⟨p, (x-p)*(y-p)*(w-p), x*y*w⟩

def gridArm (F : Grid) : Fin 4 → Arm :=
  ![armData (F 2 0) (F 0 0) (F 1 0) (F 2 1),
    armData (F 2 1) (F 0 1) (F 1 1) (F 2 0),
    armData (F 0 2) (F 0 0) (F 0 1) (F 1 2),
    armData (F 1 2) (F 1 0) (F 1 1) (F 0 2)]

theorem grid_arm (F : Grid) (t : Fin 4) :
    let (i, j) := position t
    let P := gridArm F t
    numerator F i j = P.numer*(F 2 2-P.pivot) ∧ arms F i j = P.denom*F 2 2 := by
  have h01 : (0 : I) + 1 = 1 := rfl
  have h02 : (0 : I) + 2 = 2 := rfl
  have h11 : (1 : I) + 1 = 2 := rfl
  have h12 : (1 : I) + 2 = 0 := rfl
  have h21 : (2 : I) + 1 = 0 := rfl
  have h22 : (2 : I) + 2 = 1 := rfl
  fin_cases t <;> constructor <;>
    simp [gridArm, armData, numerator, gaps, arms, h01, h02, h11, h12, h21, h22] <;> ring

theorem collision (P Q : Arm) (r s z : ℤ) :
    (Int.gcd (residual P r z) (residual Q s z) : ℤ) ∣ determinant P Q r s := by
  have a := (Int.gcd_dvd_left (residual P r z) (residual Q s z)).mul_left (linearCoeff Q s)
  have b := (Int.gcd_dvd_right (residual P r z) (residual Q s z)).mul_left (linearCoeff P r)
  have e : determinant P Q r s =
      linearCoeff Q s * residual P r z - linearCoeff P r * residual Q s z := by
    unfold determinant residual
    ring
  rw [e]
  exact dvd_sub a b

/-- Two arm parameters share a single affine coordinate 1/z. -/
theorem affine_arms {K : Type*} [Field K] {C E A B z : K} (cn : C ≠ 0)
    (an : A ≠ 0) (zn : z ≠ 0) :
    E*(1-B/z) = (E*(B/A)/C) * (C*(1-A/z)) + E*(1-B/A) := by
  field_simp [cn, an, zn]
  ring

theorem recover_arm {K : Type*} [Field K] {C A z : K} (cn : C ≠ 0) (an : A ≠ 0)
    (zn : z ≠ 0) :
    C-C*(1-A/z) ≠ 0 ∧ z = C*A/(C-C*(1-A/z)) := by
  have h : C-C*(1-A/z) = C*A/z := by field_simp [zn]; ring
  rw [h]
  have prod := mul_ne_zero cn an
  refine ⟨div_ne_zero prod zn, ?_⟩
  field_simp [prod, zn]

/-- The two arm pivots on the same line have a negative cubic slope. -/
theorem same_line_slope {K : Type*} [Field K] {a b s t : K}
    (an : a ≠ 0) (bn : b ≠ 0) (ab : a ≠ b) (sn : s ≠ 0) (tn : t ≠ 0)
    (as₀ : a+s ≠ 0) (at₀ : a+t ≠ 0) (bs₀ : b+s ≠ 0) (bt₀ : b+t ≠ 0) :
    let C := (1-a/b)*(s*t/((a+s)*(a+t)))
    let E := (1-b/a)*(s*t/((b+s)*(b+t)))
    E*(b/a)/C = -(b/a)^2*((a+s)*(a+t))/((b+s)*(b+t)) := by
  dsimp only
  have h : 1-a/b ≠ 0 := by
    intro e
    have p : a/b = 1 := by exact (sub_eq_zero.mp e).symm
    exact ab (by simpa using (div_eq_iff bn).mp p)
  field_simp [an, bn, h, sn, tn, as₀, at₀, bs₀, bt₀, sub_ne_zero.mpr ab.symm]
  ring

theorem slope_cube {a b x y v w : ℚ} (an : a ≠ 0) (vn : v ≠ 0) (wn : w ≠ 0) :
    -(b^3/a^3)^2*(x^3*y^3)/(v^3*w^3) = -(b^2*x*y/(a^2*v*w))^3 := by
  field_simp [an, vn, wn]

/- The rational function D(q) has order +1 at the two inner branches
and order -1 at the two outer branches. In a quotient, a meeting of equal
orders removes two entries and a meeting of opposite orders removes one. -/
def overlapLoss (a b c : ℤ) : ℕ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    if a*branch i+b = c*branch j then
      if isZeroBranch i = isZeroBranch j then 2 else 1
    else 0

def affineBranchCount (a b c : ℤ) := 8 - overlapLoss a b c

/-- Any affine map with at least two meetings is determined by such a pair.
The only cases below four remaining branches are the two symmetries of D. -/
theorem affine_samples : ∀ i j k l : Fin 4,
    i ≠ j → k ≠ l →
    let c := branch j - branch i
    let a := branch l - branch k
    let b := c*branch k - a*branch i
    (a = c ∧ b = 0) ∨ (a = -c ∧ b = c) ∨ 4 ≤ affineBranchCount a b c := by
  decide +kernel

theorem matched_slope_height : ∀ i j k l : Fin 4,
    i ≠ j → k ≠ l →
    let m : ℚ := ((branch l : ℚ) - branch k)/((branch j : ℚ) - branch i)
    m.num.natAbs ≤ 3 ∧ m.den ≤ 3 := by
  decide +kernel

/-- In the bounded set of slopes coming from two branch matches,
a rational cube can only be one, zero or minus one. -/
theorem small_cube {x : ℚ} (hn : (x^3).num.natAbs ≤ 3) (hd : (x^3).den ≤ 3) :
    x^3 = -1 ∨ x^3 = 0 ∨ x^3 = 1 := by
  have small (n : ℕ) (h : n^3 ≤ 3) : n ≤ 1 := by
    by_contra! e
    have v := Nat.pow_le_pow_left (show 2 ≤ n by omega) 3
    change 8 ≤ n^3 at v
    omega
  have a : |x.num| ≤ 1 := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (small _ (by simpa only [Rat.num_pow, Int.natAbs_pow] using hn))
  have d : x.den = 1 := by
    have v := small _ (by simpa only [Rat.den_pow] using hd)
    have p := x.pos
    omega
  have ax := abs_le.mp a
  have e : x.num = -1 ∨ x.num = 0 ∨ x.num = 1 := by omega
  rw [← Rat.coe_int_num_of_den_eq_one d]
  rcases e with e|e|e <;> norm_num [e]

theorem affine_coordinates {K : Type*} [Field K] {m b x y u v : K}
    (hx : m*x+b=u) (hy : m*y+b=v) :
    m*(y-x)=v-u ∧ b*(y-x)=(y-x)*u-(v-u)*x := by
  constructor
  · linear_combination hy - hx
  · linear_combination (y-x)*hx - x*(hy-hx)

theorem two_matches_cube {x b : ℚ} {i j k l : Fin 4} (ij : i ≠ j) (kl : k ≠ l)
    (hi : x^3*(branch i : ℚ)+b = (branch k : ℚ))
    (hj : x^3*(branch j : ℚ)+b = (branch l : ℚ)) :
    x^3 = -1 ∨ x^3 = 1 := by
  have inj : Function.Injective branch := by decide +kernel
  have hn {a b : Fin 4} (ne : a ≠ b) : (branch a : ℚ)-(branch b : ℚ) ≠ 0 := by
    intro eq
    exact ne (inj (by exact_mod_cast sub_eq_zero.mp eq))
  have e : x^3 = ((branch l : ℚ) - branch k)/((branch j : ℚ)-branch i) :=
    (eq_div_iff (hn ij.symm)).mpr (affine_coordinates hi hj).1
  have bounds := matched_slope_height i j k l ij kl
  dsimp only at bounds
  rw [← e] at bounds
  rcases small_cube bounds.1 bounds.2 with hm | hm | hm
  · exact Or.inl hm
  · exact False.elim ((div_ne_zero (hn kl.symm) (hn ij.symm)) (e.symm.trans hm))
  · exact Or.inr hm

/-- D(x) = D(y) has exactly the two expected affine possibilities whenever
the denominators are nonzero. -/
theorem class_cross_difference (x y : ℚ) :
    (2+x-x^2)*(20+y-y^2) - (2+y-y^2)*(20+x-x^2) =
      18*(x-y)*(1-x-y) := by ring

def rectValue {K : Type*} [Field K] (a b : K) := (a+b-1)/(a*b)

theorem rect_complement {K : Type*} [Field K] {a b : K} (an : a ≠ 0) (bn : b ≠ 0) :
    rectValue a b = 1-((1-a)/a)*((1-b)/b) := by
  unfold rectValue
  field_simp [an, bn]
  ring

def lineSlope {K : Type*} [Field K] (A B C D : K) := -(A/B)*(C/D)
def lineIntercept {K : Type*} [Field K] (A B C D : K) := (1-A/B)*(1-C/D)

theorem same_line_normalized {K : Type*} [Field K] {a b c d : K}
    (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0)
    (bc : b+c-1 ≠ 0) (bd : b+d-1 ≠ 0) :
    let A := rectValue a c
    let B := rectValue b c
    let C := rectValue a d
    let D := rectValue b d
    let m := -(b/a)^2*((a+c-1)*(a+d-1))/((b+c-1)*(b+d-1))
    let beta := (1-b/a)^2*((c-1)*(d-1))/((b+c-1)*(b+d-1))
    m = lineSlope A B C D ∧ beta = lineIntercept A B C D := by
  dsimp only [rectValue, lineSlope, lineIntercept]
  constructor
  · field_simp [an, bn, cn, dn, bc, bd]
  · field_simp [an, bn, cn, dn, bc, bd]
    ring

theorem coupled_coefficients {K : Type*} [Field K] {A B C D : K}
    (bn : B ≠ 0) (cn : C ≠ 0) (dn : D ≠ 0) :
    let m := lineSlope A B C D
    let b := lineIntercept A B C D
    let m' := lineSlope A C B D
    let b' := lineIntercept A C B D
    let k := C/B
    m = k^2*m' ∧ 1-m-b = k*(1-m'-b') ∧
      m'*(1-m-b)^2=m*(1-m'-b')^2 := by
  dsimp only [lineSlope, lineIntercept]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [bn, cn, dn] <;> ring

theorem recover_scale {K : Type*} [Field K] {A B C D t : K}
    (tn : t ≠ 0) (dd : A*D-B*C ≠ 0)
    (ee : (1-t*A)*(1-t*D) = (1-t*B)*(1-t*C)) :
    t = (A+D-B-C)/(A*D-B*C) := by
  apply (eq_div_iff dd).mpr
  apply mul_left_cancel₀ tn
  linear_combination ee

theorem shared_trace {K : Type*} [Field K] {A B C D : K}
    (an : A ≠ 0) (bn : B ≠ 0) (cn : C ≠ 0) (dn : D ≠ 0) :
    let m := lineSlope A B C D
    let beta := lineIntercept A B C D
    (1-m-beta)^2/(-m) = A*D/(B*C)+2+B*C/(A*D) := by
  dsimp only [lineSlope, lineIntercept]
  field_simp [an, bn, cn, dn]
  ring

theorem coupled_intercepts {K : Type*} [Field K] {x y z w : K}
    (bn : 1-y*z ≠ 0) (cn : 1-x*w ≠ 0) (dn : 1-y*w ≠ 0) :
    let A := 1-x*z
    let B := 1-y*z
    let C := 1-x*w
    let D := 1-y*w
    lineIntercept A B C D * lineIntercept A C B D =
      (1-A*D/(B*C))^2*(x*y*z*w)*(B*C/D^2) := by
  have left (A B C D : K) (hb : B ≠ 0) (hc : C ≠ 0) (hd : D ≠ 0) :
      lineIntercept A B C D * lineIntercept A C B D =
        ((B-A)*(D-C)*(C-A)*(D-B))/(B*C*D^2) := by
    unfold lineIntercept
    field_simp [hb, hc, hd]
  have right (A B C D T : K) (hb : B ≠ 0) (hc : C ≠ 0) (hd : D ≠ 0) :
      (1-A*D/(B*C))^2*T*(B*C/D^2) = (B*C-A*D)^2*T/(B*C*D^2) := by
    field_simp [hb, hc, hd]
  dsimp only
  rw [left _ _ _ _ bn cn dn, right _ _ _ _ _ bn cn dn]
  congr 1
  ring

theorem shared_shape_cubic {K : Type*} [Field K] {xi k v u : K} (un : u ≠ 0)
    (eq : (1-xi*k*(v^3)^2*u^3)*(1-u^3) = (1-v^3*u^3)*(1-k*v^3*u^3)) :
    k*(xi-1)*(v^2*u)^3 = 1-(1+k)*v^3+xi*k*v^6 := by
  apply mul_left_cancel₀ (pow_ne_zero 3 un)
  linear_combination eq

theorem shared_shape_discriminant {xi k : ℚ} (hk : 0 < k) (hx : xi < 1) :
    0 < (1+k)^2 - 4*xi*k := by
  nlinarith only [sq_nonneg (1-k), mul_pos hk (sub_pos.mpr hx)]

/-- In the same-line case the determinant contains the product of the
three signed gaps. The remaining factor has degree four in cube values. -/
theorem same_line_determinant (p q s t r v : ℤ) :
    let A := (q-p)*s*t
    let B := q*(p+s)*(p+t)
    let C := p*(q+s)*(q+t)
    determinant ⟨p,A,B⟩ ⟨q,-A,C⟩ r v =
      A*(-(q-p)^2*s*t+r*q^2*(p+s)*(p+t)+v*p^2*(q+s)*(q+t)) := by
  dsimp only [determinant, linearCoeff, constantCoeff]
  ring

/-- Leading cube-value coefficients in the existing ellipse layout. -/
def ellipseLeading : Grid :=
  let c (i : Fin 8) := (WholeSquareFibreHeightControl.coefficients i).1 ^ 3
  ![![c 0, c 3, c 4], ![c 2, c 1, c 5], ![c 6, c 7, c 4 + c 6 - c 0]]

theorem leading_determinants : ∀ (i j r s : Fin 4), i ≠ j →
    determinant (gridArm ellipseLeading i) (gridArm ellipseLeading j) (branch r) (branch s) ≠ 0 := by
  decide +kernel

#print axioms sample_additive
#print axioms private_samples
#print axioms fibre_coordinate
#print axioms grid_arm
#print axioms collision
#print axioms affine_arms
#print axioms recover_arm
#print axioms same_line_slope
#print axioms slope_cube
#print axioms affine_samples
#print axioms matched_slope_height
#print axioms small_cube
#print axioms affine_coordinates
#print axioms two_matches_cube
#print axioms class_cross_difference
#print axioms rect_complement
#print axioms same_line_normalized
#print axioms coupled_coefficients
#print axioms recover_scale
#print axioms shared_trace
#print axioms coupled_intercepts
#print axioms shared_shape_cubic
#print axioms shared_shape_discriminant
#print axioms same_line_determinant
#print axioms leading_determinants

end OMA.SemiMagicCubes.WholeSquarePivotPairClasses
