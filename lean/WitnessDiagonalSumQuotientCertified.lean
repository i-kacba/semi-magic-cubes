import WitnessDiagonalSumQuotient
import WitnessFixedStepTriplesControl

/-! Complete finite search on the plane cubic and the actual lifting test. -/

namespace OMA.WitnessDiagonalSumQuotient

open OMA.WitnessCommonProduct (sqrt? sqrt_of_square)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

abbrev Point := ℚ × ℚ

def f₀ : ℚ := 305538220400832
def f₁ : ℚ := -160362631929888
def f₂ : ℚ := 27359898799104
def f₃ : ℚ := -1520097539437

def eval (x : ℚ) : ℚ := f₀+f₁*x+f₂*x^2+f₃*x^3
def derivative (x : ℚ) : ℚ := f₁+2*f₂*x+3*f₃*x^2

theorem quotient_cubic (x : ℚ) : quotient x=eval x := by
  unfold quotient offset product eval f₀ f₁ f₂ f₃
  ring

def value (p : Point) : ℚ := p.2^3-eval p.1
def shift (p d : Point) (t : ℚ) : Point := (p.1+t*d.1,p.2+t*d.2)
def direction (p q : Point) : Point := (q.1-p.1,q.2-p.2)
def tangent (p : Point) : Point := (3*p.2^2,derivative p.1)
def linear (p d : Point) : ℚ := 3*p.2^2*d.2-derivative p.1*d.1
def quadratic (p d : Point) : ℚ := 3*p.2*d.2^2-(f₂+3*f₃*p.1)*d.1^2
def leading (d : Point) : ℚ := d.2^3-f₃*d.1^3

theorem leading_ne_zero {d : Point} (hd : d≠(0,0)) : leading d≠0 := by
  intro h
  have he : d.2^3=f₃*d.1^3 := sub_eq_zero.mp h
  by_cases hx : d.1=0
  · have hy : d.2=0 := by
      rw [hx,zero_pow (by decide : 3≠0),mul_zero,pow_eq_zero_iff (by decide : 3≠0)] at he
      exact he
    exact hd (Prod.ext hx hy)
  · have ratio : (d.2/d.1)^3=f₃ := by
      rw [div_pow,he,mul_div_cancel_right₀ _ (pow_ne_zero 3 hx)]
    have hcube := cubeRat_of_cube (d.2/d.1)
    rw [ratio] at hcube
    have hf : cubeRat f₃=false := by decide +kernel
    rw [hf] at hcube
    cases hcube

theorem line_polynomial (p d : Point) (t : ℚ) :
    value (shift p d t)-value p=
      t*linear p d+t^2*quadratic p d+t^3*leading d := by
  unfold value shift eval linear quadratic leading derivative
  ring

theorem tangent_factor (p : Point) (t : ℚ) :
    value (shift p (tangent p) t)-value p=
      t^2*(quadratic p (tangent p)+t*leading (tangent p)) := by
  rw [line_polynomial]
  have e : linear p (tangent p)=0 := by unfold linear tangent; ring
  rw [e]
  ring

theorem secant_factor {p q : Point} (h : value p=value q) (t : ℚ) :
    value (shift p (direction p q) t)-value p=
      t*(t-1)*(leading (direction p q)*t-linear p (direction p q)) := by
  have atOne : shift p (direction p q) 1=q := by
    rcases p with ⟨px,py⟩
    rcases q with ⟨qx,qy⟩
    simp [shift,direction]
  have e := line_polynomial p (direction p q) 1
  rw [atOne,h,sub_self] at e
  norm_num at e
  rw [line_polynomial]
  linear_combination -t^2*e

def third (p q : Point) : Option Point :=
  let d := if p=q then tangent p else direction p q
  if leading d=0 then none else
    let t := if p=q then -(quadratic p d)/leading d else linear p d/leading d
    some (shift p d t)

theorem tangent_covered {p : Point} {t : ℚ} (ht : t≠0) (hd : tangent p≠(0,0))
    (h : value (shift p (tangent p) t)=value p) :
    third p p=some (shift p (tangent p) t) := by
  have hn := leading_ne_zero hd
  have e := sub_eq_zero.mpr h
  rw [tangent_factor] at e
  have residual := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 ht)
  have param : t=-(quadratic p (tangent p))/leading (tangent p) := by
    apply (eq_div_iff hn).mpr
    linear_combination residual
  simp [third, hn, ←param]

theorem secant_covered {p q : Point} {t : ℚ} (hpq : p≠q) (ht : t≠0) (ht₁ : t≠1)
    (h : value p=value q) (hr : value (shift p (direction p q) t)=value p) :
    third p q=some (shift p (direction p q) t) := by
  have hd : direction p q≠(0,0) := by
    intro e
    exact hpq (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst e)).symm
      (sub_eq_zero.mp (congrArg Prod.snd e)).symm)
  have hn := leading_ne_zero hd
  have e := sub_eq_zero.mpr hr
  rw [secant_factor h] at e
  have residual := (mul_eq_zero.mp e).resolve_left (mul_ne_zero ht (sub_ne_zero.mpr ht₁))
  have param : t=linear p (direction p q)/leading (direction p q) := by
    apply (eq_div_iff hn).mpr
    linear_combination residual
  simp [third, hpq, hn, ←param]

def advance (P : List Point) : List Point :=
  (P ++ P.flatMap (fun p => P.filterMap (third p))).eraseDups

def level : ℕ → List Point
  | 0 => [(6,-2814)]
  | n+1 => advance (level n)

theorem level_exact {n : ℕ} {r : Point} : r ∈ level (n+1) ↔
    r ∈ level n ∨ ∃ p ∈ level n, ∃ q ∈ level n, third p q=some r := by
  simp [level,advance,List.mem_flatMap,List.mem_filterMap,List.mem_eraseDups]

def tested : List Point := ((level 4) ++ (level 4).filterMap (third (6,-2814))).eraseDups

theorem tested_exact {p : Point} : p ∈ tested ↔
    p ∈ level 4 ∨ ∃ q ∈ level 4, third (6,-2814) q=some p := by
  simp [tested,List.mem_eraseDups,List.mem_filterMap]

def candidate (p : Point) : Prop := 0<p.1 ∧ p.1<12 ∧ 0<p.2
instance (p : Point) : Decidable (candidate p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def reject (p : Point) : Bool :=
  !decide (candidate p) || !(sqrt? (disc p.1)).isSome

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem checked_points :
    tested.all (fun p => decide (value p=0))=true ∧ tested.all reject=true := by
  decide +kernel

theorem full_round_counts : (List.range 5).map (fun n => (level n).length)=[1,2,3,5,9] := by
  decide +kernel

theorem final_counts :
    tested.length=12 ∧ (tested.filter (fun p => decide (candidate p))).length=5 ∧
      tested.all (fun p => decide (tangent p≠(0,0) ∧ (candidate p → disc p.1<0)))=true := by
  decide +kernel

theorem no_rectangle_lift {p : Point} (hm : p ∈ tested) (hc : candidate p) :
    ¬ ∃ y u : ℚ, y+u=13 ∧ p.1^3+(12-p.1)^3=y^3+u^3 := by
  intro ⟨y,u,hs,he⟩
  have hb := square_of_rectangle hs he
  have check := List.all_eq_true.mp checked_points.2 p hm
  have isSquare : (sqrt? (disc p.1)).isSome=true := by
    rcases le_total 0 (u-y) with pos | neg
    · rw [←hb,sqrt_of_square pos]
      rfl
    · have eq : (-(u-y))^2=disc p.1 := by rw [neg_sq,hb]
      rw [←eq,sqrt_of_square (neg_nonneg.mpr neg)]
      rfl
  simp [reject,hc,isSquare] at check

def controlX : ℚ := 3449/1230
def controlY : ℚ := 813/205
def controlU : ℚ := 1852/205

def controlRoots : List ℚ :=
  [controlX,controlY,controlU,12-controlX,low controlX controlY,high controlX controlY,
    low controlX controlU,high controlX controlU]

def controlValues : Fin 3 → Fin 3 → ℚ :=
  let g := controlRoots
  ![![g[7]!^3,g[1]!^3,g[4]!^3],
    ![g[0]!^3,forced controlX controlY controlU,g[3]!^3],
    ![g[5]!^3,g[2]!^3,g[6]!^3]]

theorem control_real :
    controlY+controlU=13 ∧ controlX^3+(12-controlX)^3=controlY^3+controlU^3 ∧
    controlY-controlX≠7/6 ∧ 12-controlX-controlU≠1/6 ∧
    controlRoots.Nodup ∧ controlRoots.all (fun r => decide (0<r))=true ∧
    0<forced controlX controlY controlU ∧
    forced controlX controlY controlU ∉ controlRoots.map (·^3) := by decide +kernel

theorem control_noncube : ¬ ∃ z : ℚ, z^3=forced controlX controlY controlU := by
  have h : cubeRat (forced controlX controlY controlU)=false := by decide +kernel
  rintro ⟨z,hz⟩
  rw [←hz,cubeRat_of_cube] at h
  cases h

theorem control_sums :
    (∀ i, ∑ j, controlValues i j = (∑ j, controlValues 0 j)) ∧
    (∀ j, ∑ i, controlValues i j = (∑ j, controlValues 0 j)) := by
  constructor <;> intro i <;> fin_cases i <;> decide +kernel

theorem control_primitive :
    ((OMA.WitnessFixedStepTriples.Control.primitive controlRoots).min?).getD 0 = 1617581 := by
  decide +kernel

theorem branch_discriminant :
    18*f₃*f₂*f₁*f₀-4*f₂^3*f₀+f₂^2*f₁^2-4*f₃*f₁^3-27*f₃^2*f₀^2≠0 := by
  decide +kernel

end OMA.WitnessDiagonalSumQuotient

#print axioms OMA.WitnessDiagonalSumQuotient.quotient_cubic
#print axioms OMA.WitnessDiagonalSumQuotient.leading_ne_zero
#print axioms OMA.WitnessDiagonalSumQuotient.line_polynomial
#print axioms OMA.WitnessDiagonalSumQuotient.tangent_factor
#print axioms OMA.WitnessDiagonalSumQuotient.secant_factor
#print axioms OMA.WitnessDiagonalSumQuotient.tangent_covered
#print axioms OMA.WitnessDiagonalSumQuotient.secant_covered
#print axioms OMA.WitnessDiagonalSumQuotient.level_exact
#print axioms OMA.WitnessDiagonalSumQuotient.tested_exact
#print axioms OMA.WitnessDiagonalSumQuotient.checked_points
#print axioms OMA.WitnessDiagonalSumQuotient.full_round_counts
#print axioms OMA.WitnessDiagonalSumQuotient.final_counts
#print axioms OMA.WitnessDiagonalSumQuotient.no_rectangle_lift
#print axioms OMA.WitnessDiagonalSumQuotient.control_real
#print axioms OMA.WitnessDiagonalSumQuotient.control_noncube
#print axioms OMA.WitnessDiagonalSumQuotient.control_sums
#print axioms OMA.WitnessDiagonalSumQuotient.control_primitive
#print axioms OMA.WitnessDiagonalSumQuotient.branch_discriminant
