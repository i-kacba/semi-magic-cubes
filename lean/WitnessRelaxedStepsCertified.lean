import WitnessRelaxedSteps
import WitnessDoubleArm

/-! Exact coverage and lift tests for the finite two-step conic experiment. -/

namespace OMA.WitnessRelaxedSteps

open OMA.WitnessFixedStepTriples
open OMA.WitnessCubeClassJoin (Point cubeRat cubeRat_of_cube)
open OMA.WitnessDoubleArm (numeratorPass numeratorPass_of_cube)

theorem conic_factor {h k a b : ℚ} (ha : profile h k a b=0) (m d : ℚ) :
    profile h k (a+d) (b+m*d) =
      3*d*(2*(h*a-k*b*m)+d*(h-k*m^2)) := by
  unfold profile at *
  linear_combination ha

theorem conic_residual {h k a b m d : ℚ} (ha : profile h k a b=0)
    (hn : h-k*m^2≠0) (hd : d≠0) (hx : profile h k (a+d) (b+m*d)=0) :
    d= -2*(h*a-k*b*m)/(h-k*m^2) := by
  rw [conic_factor ha] at hx
  have e := (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (by decide : (3:ℚ)≠0) hd)
  exact (eq_div_iff hn).mpr (by linear_combination e)

def stepKey (s : Strip) : List ℚ := (steps s).map (fun r => r/step s.first)

def passes (s : Strip) (l : Lane) (p : Point) : Bool :=
  let n := ninth s l p
  decide (eligible s l p) && numeratorPass n && cubeRat n

def check (c : Choice) : Bool :=
  (generated c).all fun s => lanes.all fun l => (points s l).all fun p => !(passes s l p)

theorem scope_length : scope.length=12 := by decide +kernel

def choiceAt (i : Fin 12) : Choice := scope[i.val]'(by rw [scope_length]; exact i.isLt)

def Audit (i : Fin 12) : Prop :=
  let c := choiceAt i
  let rows := generated c
  let n := if i.val < 8 then 1 else 2
  (conic c).isSome = true ∧ rows.length=n ∧ (rows.map report).sum=3*n ∧
    rows.all (fun s => decide (stepKey s ≠ [1,19/49,7/49])) = true ∧ check c=true

instance (i : Fin 12) : Decidable (Audit i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem audit0 : Audit 0 := by decide +kernel
theorem audit1 : Audit 1 := by decide +kernel
theorem audit2 : Audit 2 := by decide +kernel
theorem audit3 : Audit 3 := by decide +kernel
theorem audit4 : Audit 4 := by decide +kernel
theorem audit5 : Audit 5 := by decide +kernel
theorem audit6 : Audit 6 := by decide +kernel
theorem audit7 : Audit 7 := by decide +kernel
theorem audit8 : Audit 8 := by decide +kernel
theorem audit9 : Audit 9 := by decide +kernel
theorem audit10 : Audit 10 := by decide +kernel
theorem audit11 : Audit 11 := by decide +kernel

theorem audit (i : Fin 12) : Audit i := by
  fin_cases i
  · exact audit0
  · exact audit1
  · exact audit2
  · exact audit3
  · exact audit4
  · exact audit5
  · exact audit6
  · exact audit7
  · exact audit8
  · exact audit9
  · exact audit10
  · exact audit11

theorem exact_rejection {c : Choice} (hc : c ∈ scope) : check c = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  have hi' : i < 12 := by simpa only [scope_length] using hi
  exact (audit ⟨i,hi'⟩).2.2.2.2

theorem excluded {s : Strip} (hs : s ∈ candidateStrips) {l : Lane} (hl : l ∈ lanes)
    {p : Point} (hp : p ∈ points s l) (he : eligible s l p) :
    ¬ ∃ x : ℚ, x^3=ninth s l p := by
  obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp hs
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (exact_rejection hc) s hr) l hl) p hp
  rintro ⟨x,hx⟩
  change (!(decide (eligible s l p) && numeratorPass (ninth s l p) && cubeRat (ninth s l p)))=true at h
  rw [←hx,decide_eq_true he,numeratorPass_of_cube,cubeRat_of_cube] at h
  cases h

/-! One positive eight-cell control at the first weight, retaining steps 49 and 7. -/

def exampleLane : Lane := ⟨0,2,1⟩
def exampleChoice : Choice := ⟨exampleLane,false,1/2⟩
def exampleStrip : Strip := (generated exampleChoice).headD seed
def examplePoint : Point :=
  ((points exampleStrip exampleLane).find? fun p => decide (eligible exampleStrip exampleLane p)).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem example_scope :
    exampleChoice ∈ scope ∧ exampleStrip ∈ generated exampleChoice ∧ exampleLane ∈ lanes ∧
    examplePoint ∈ points exampleStrip exampleLane ∧ eligible exampleStrip exampleLane examplePoint ∧
    step exampleStrip.first=49 ∧ step exampleStrip.last=7 ∧ step exampleStrip.middle≠19 := by
  decide +kernel

theorem example_noncube : ¬ ∃ x : ℚ, x^3=ninth exampleStrip exampleLane examplePoint :=
  excluded (List.mem_flatMap.mpr ⟨exampleChoice,example_scope.1,example_scope.2.1⟩)
    example_scope.2.2.1 example_scope.2.2.2.1 example_scope.2.2.2.2.1

def equalSums (g : Fin 3 → Fin 3 → ℚ) : Prop :=
  (∀ i, ∑ j, g i j = (∑ j, g 0 j)) ∧ (∀ j, ∑ i, g i j = (∑ j, g 0 j))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem example_sums : equalSums (squareValues exampleStrip exampleLane examplePoint) := by
  constructor <;> intro i <;> fin_cases i <;> decide +kernel

end OMA.WitnessRelaxedSteps

#print axioms OMA.WitnessRelaxedSteps.conic_factor
#print axioms OMA.WitnessRelaxedSteps.conic_residual
#print axioms OMA.WitnessRelaxedSteps.scope_length
#print axioms OMA.WitnessRelaxedSteps.audit
#print axioms OMA.WitnessRelaxedSteps.exact_rejection
#print axioms OMA.WitnessRelaxedSteps.excluded
#print axioms OMA.WitnessRelaxedSteps.example_scope
#print axioms OMA.WitnessRelaxedSteps.example_noncube
#print axioms OMA.WitnessRelaxedSteps.example_sums
