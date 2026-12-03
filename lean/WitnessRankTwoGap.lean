import WitnessRankTwoBox

/-! Two complete rounds of secants and tangents on the fixed cube difference. -/

namespace OMA.WitnessRankTwoGap

open OMA.WitnessRankTwo (Point total curveSum)

def gap : ℚ := 619^3-618^3
def value (weights p : Point) : ℚ := weights.1*p.1^3-weights.2*p.2^3
def direction (p q : Point) : Point := (q.1-p.1,q.2-p.2)
def tangentDirection (weights p : Point) : Point := (weights.2*p.2^2,weights.1*p.1^2)
def shift (p d : Point) (t : ℚ) : Point := (p.1+t*d.1,p.2+t*d.2)
def linear (weights p d : Point) : ℚ := 3*(weights.1*p.1^2*d.1-weights.2*p.2^2*d.2)
def quadratic (weights p d : Point) : ℚ := 3*(weights.1*p.1*d.1^2-weights.2*p.2*d.2^2)

theorem line_polynomial (weights p d : Point) (t : ℚ) :
    value weights (shift p d t) - value weights p =
      t*linear weights p d + t^2*quadratic weights p d + t^3*value weights d := by
  unfold value shift linear quadratic
  ring

theorem secant_factor {weights p q : Point} (h : value weights p = value weights q) (t : ℚ) :
    value weights (shift p (direction p q) t)-value weights p =
      t*(t-1)*(value weights (direction p q)*t-linear weights p (direction p q)) := by
  have hv : shift p (direction p q) 1=q := by
    rcases p with ⟨r,s⟩
    rcases q with ⟨u,v⟩
    simp [shift,direction]
  have hc := line_polynomial weights p (direction p q) 1
  rw [hv, h, sub_self] at hc
  norm_num at hc
  rw [line_polynomial]
  linear_combination -t^2 * hc

theorem tangent_factor (weights p : Point) (t : ℚ) :
    value weights (shift p (tangentDirection weights p) t)-value weights p =
      t^2*(quadratic weights p (tangentDirection weights p)+t*value weights (tangentDirection weights p)) := by
  have h : linear weights p (tangentDirection weights p)=0 := by unfold linear tangentDirection; ring
  rw [line_polynomial,h]
  ring

def secant (weights p q : Point) : Option Point :=
  let d := direction p q
  if value weights d = 0 then none else some (shift p d (linear weights p d / value weights d))

def tangent (weights p : Point) : Option Point :=
  let d := tangentDirection weights p
  if value weights d = 0 then none else some (shift p d (-quadratic weights p d / value weights d))

def third (weights p q : Point) : Option Point :=
  if p=q then tangent weights p else secant weights p q

theorem third_preserves {weights p q w : Point} {c : ℚ} (hp : value weights p=c) (hq : value weights q=c)
    (hw : third weights p q=some w) : value weights w=c := by
  by_cases he : p=q
  · subst q
    let d := tangentDirection weights p
    let t := -quadratic weights p d / value weights d
    rw [third, if_pos rfl] at hw
    change (if value weights d=0 then none else some (shift p d t))=some w at hw
    by_cases hd : value weights d = 0
    · simp [hd] at hw
    have ew : shift p d t=w := by simpa [hd] using hw
    have ht : t*value weights d = -quadratic weights p d := by dsimp [t]; field_simp
    rw [← ew]
    have e : value weights (shift p d t)-value weights p=
        t^2*(quadratic weights p d+t*value weights d) := tangent_factor weights p t
    rw [hp,ht,add_neg_cancel,mul_zero] at e
    linarith
  · let d := direction p q
    let t := linear weights p d / value weights d
    rw [third, if_neg he] at hw
    change (if value weights d=0 then none else some (shift p d t))=some w at hw
    by_cases hd : value weights d = 0
    · simp [hd] at hw
    have ew : shift p d t=w := by simpa [hd] using hw
    have ht : value weights d*t = linear weights p d := by dsimp [t]; field_simp
    rw [← ew]
    have e : value weights (shift p d t)-value weights p=
        t*(t-1)*(value weights d*t-linear weights p d) :=
      secant_factor (hp.trans hq.symm) t
    rw [hp,ht,sub_self,mul_zero] at e
    linarith

def advance (weights : Point) (points : List Point) : List Point :=
  (points ++ (points.flatMap fun p => points.filterMap (third weights p))).eraseDups

theorem mem_advance {L : List Point} {weights w : Point} :
    w ∈ advance weights L ↔ w ∈ L ∨ ∃ p ∈ L, ∃ q ∈ L, third weights p q = some w := by
  simp [advance,List.mem_eraseDups,List.mem_flatMap,List.mem_filterMap]

theorem advance_preserves {L : List Point} {weights : Point} {c : ℚ}
    (hL : ∀ p ∈ L, value weights p=c) : ∀ p ∈ advance weights L, value weights p=c := by
  intro p hp
  rcases mem_advance.mp hp with hp | ⟨r,hr,h,hh,eq⟩
  · exact hL p hp
  · exact third_preserves (hL r hr) (hL h hh) eq

def seeds : List Point := [(178,165),(115,72),(619,618),(-165,-178),(-72,-115),(-618,-619)]
def roundOne : List Point := advance (1,1) seeds
def roundTwo : List Point := advance (1,1) roundOne

theorem seeds_on_gap : ∀ p ∈ seeds, value (1,1) p=gap := by
  have h : seeds.all (fun p => decide (value (1,1) p=gap)) = true := by decide +kernel
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem roundTwo_on_gap : ∀ p ∈ roundTwo, value (1,1) p=gap :=
  advance_preserves (advance_preserves seeds_on_gap)

def forced (p : Point) : ℚ := curveSum true-p.1^3
def positive (p : Point) : Prop := 0 < p.1 ∧ 0 < p.2
instance (p : Point) : Decidable (positive p) := inferInstanceAs (Decidable (0 < p.1 ∧ 0 < p.2))

def cubeNat (n : ℕ) : Bool := (Nat.nthRoot 3 n)^3 == n
def cubeRat (v : ℚ) : Bool := cubeNat v.num.natAbs && cubeNat v.den

theorem cubeRat_pow (e : ℚ) : cubeRat (e^3) = true := by
  simp [cubeRat,cubeNat,Rat.num_pow,Rat.den_pow,Int.natAbs_pow,Nat.nthRoot_pow (by decide : 3 ≠ 0)]

def check (p : Point) : Bool :=
  if positive p ∧ 0 < forced p then
    p == (115,72) || p == (178,165) || !cubeRat (forced p)
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_ok : roundTwo.all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem search_counts : roundOne.length=24 ∧ roundTwo.length=128 ∧
    (roundTwo.filter (fun p => decide (positive p))).length=41 ∧
    (roundTwo.filter (fun p => decide (positive p ∧ 0 < forced p))).length=38 := by
  decide +kernel

theorem only_marked {p : Point} (hp : p ∈ roundTwo) (hpos : positive p)
    {e : ℚ} (he : 0 < e) (hc : e^3=forced p) : p=(115,72) ∨ p=(178,165) := by
  have hforced : 0 < forced p := by rw [← hc]; positivity
  have h := List.all_eq_true.mp check_ok p hp
  rw [check, if_pos ⟨hpos,hforced⟩] at h
  simpa [← hc,cubeRat_pow] using h

theorem no_complete_roundTwo {r h e z : ℚ} (hp : (r,h) ∈ roundTwo)
    (hr : 0 < r) (hh : 0 < h) (he : 0 < e) (hc : e^3=forced (r,h))
    (hz : z^3=total-r^3-72^3) (hne : e ≠ 678) : False := by
  rcases only_marked hp ⟨hr,hh⟩ he hc with h0 | h0
  · have eq : e^3=(678:ℚ)^3 := by rw [h0] at hc; norm_num [forced,curveSum,OMA.WitnessRankTwo.pivot,total] at hc ⊢; exact hc
    exact hne ((Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)).injective eq)
  · have eq : (543202659:ℚ)=z^3 := by
      have er := congrArg Prod.fst h0
      change r=178 at er
      rw [er] at hz
      norm_num [total] at hz ⊢
      exact hz.symm
    exact OMA.WitnessRationalSupport.rankTwo_control.2.2 ⟨z,eq⟩

end OMA.WitnessRankTwoGap

#print axioms OMA.WitnessRankTwoGap.line_polynomial
#print axioms OMA.WitnessRankTwoGap.secant_factor
#print axioms OMA.WitnessRankTwoGap.tangent_factor
#print axioms OMA.WitnessRankTwoGap.third_preserves
#print axioms OMA.WitnessRankTwoGap.mem_advance
#print axioms OMA.WitnessRankTwoGap.advance_preserves
#print axioms OMA.WitnessRankTwoGap.seeds_on_gap
#print axioms OMA.WitnessRankTwoGap.roundTwo_on_gap
#print axioms OMA.WitnessRankTwoGap.cubeRat_pow
#print axioms OMA.WitnessRankTwoGap.check_ok
#print axioms OMA.WitnessRankTwoGap.search_counts
#print axioms OMA.WitnessRankTwoGap.only_marked
#print axioms OMA.WitnessRankTwoGap.no_complete_roundTwo
