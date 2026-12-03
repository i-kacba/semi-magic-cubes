import WitnessProjectiveShift

/-! Two R51 controls and the first three rank-marked catalogue curves. -/

namespace OMA.WitnessProjectiveShift

open OMA.WitnessCubeClassJoin (Group Point points profiles pairLess cubeRat)
open OMA.WitnessMovedArm (Lane)
open OMA.WitnessMovedArm.Control (badLane goodLane)

def sorted (r : Triple) : Triple :=
  let a := min r.1 r.2.1
  let b := max r.1 r.2.1
  (min a r.2.2,max a (min b r.2.2),max b r.2.2)

def ofLane (l : Lane) : Pair := ⟨sorted l.first,sorted l.second⟩
def controlCases : List Pair := [ofLane badLane,ofLane goodLane]

def selectedGaps : List ℕ := [6095719,170548651,336080323]

def groups : List Group :=
  OMA.WitnessMixedDoubles.scope.filter fun g => selectedGaps.contains g.gap

def asLine (p : Point × ℚ) : Triple := sorted (p.1.2,p.1.1,p.2)
def sixRoots (c : Pair) : List ℚ :=
  [c.first.1,c.first.2.1,c.first.2.2,c.second.1,c.second.2.1,c.second.2.2]

def paired (g : Group) : List Pair :=
  match (points g).insertionSort (fun p q => pairLess p q = true ∨ p=q) with
  | p :: q :: _ =>
    (profiles g).flatMap fun a => (profiles g).filterMap fun b =>
      let c : Pair := ⟨asLine a,asLine b⟩
      if a.1=p ∧ b.1=q ∧ gaps c.first=gaps c.second ∧ (sixRoots c).Nodup
      then some c else none
  | _ => []

def catalogueCases : List Pair := groups.flatMap paired
def cases : List Pair := controlCases ++ catalogueCases

theorem input_scope {c : Pair} : c ∈ cases ↔
    c = ofLane badLane ∨ c = ofLane goodLane ∨ ∃ g ∈ groups, c ∈ paired g := by
  simp [cases,controlCases,catalogueCases,or_assoc]

def nearOne (c : Pair) : ℚ :=
  let (x,y,z) := c.first
  let (u,v,w) := c.second
  (y/x-1)*(w/u-1)-(v/u-1)*(z/x-1)

def markedOK (c : Pair) : Bool :=
  decide (0 < H c ∧ H c < K c ∧ gaps c.second = gaps c.first ∧
    (sixRoots c).Nodup ∧ (seeds c).length=3 ∧ nearOne c≠0) &&
  ((sixRoots c).all (fun r => decide (0 < r)) &&
    (seeds c).all (fun p => decide (value (H c) (K c) p=0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem marks_checked : cases.all markedOK = true := by decide +kernel

theorem direction_on {c : Pair} (hc : c ∈ cases) {r : Triple} (hr : r ∈ fresh c) :
    value (H c) (K c) r=0 := by
  have h := List.all_eq_true.mp marks_checked c hc
  have constraints := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
  exact fresh_on (fun p hp => of_decide_eq_true (List.all_eq_true.mp constraints p hp)) hr

def separate (c : Pair) : Bool := (cases.erase c).all fun d =>
  decide (K c*H d ≠ K d*H c) || !(cubeRat (H c/H d))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem no_duplicate_shape : cases.all separate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked_controls : controlCases.all checked = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked_catalogue : catalogueCases.all checked = true := by decide +kernel

def sizes (c : Pair) : ℕ × ℕ × ℕ :=
  ((stageOne c).length,(stageTwo c).length,
    ((fresh c).filter fun r => decide (positiveDirection r)).length)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem counts : cases.map sizes=[(3,6,2),(3,6,1),(3,6,1),(3,6,1),(3,6,1)] := by
  decide +kernel

theorem no_lift {c : Pair} (hc : c ∈ cases) {r : Triple} (hr : r ∈ fresh c)
    (hp : positiveDirection r) : ¬ ∃ x : ℚ, x^3=scalar c r := by
  have e : cases.all checked=true := by
    unfold cases
    rw [List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨checked_controls,checked_catalogue⟩
  exact reject_sound (List.all_eq_true.mp e c hc) hr hp

theorem no_physical_lift {c : Pair} (hc : c ∈ cases) {r : Triple} (hr : r ∈ fresh c)
    (hp : positiveDirection r) :
    ¬ ∃ x : ℚ, gaps (x,x*r.2.1,x*r.2.2)=(H c,K c) := by
  rintro ⟨x,hg⟩
  have one_lt : (1:ℚ) < r.2.1^3 := by
    simpa using (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) hp.2.1
  have hu := (sub_pos.mpr one_lt).ne'
  have first := congrArg Prod.fst hg
  change (x*r.2.1)^3-x^3=H c at first
  apply no_lift hc hr hp
  refine ⟨x,(eq_div_iff hu).mpr ?_⟩
  rw [mul_pow] at first
  linear_combination first

end OMA.WitnessProjectiveShift

#print axioms OMA.WitnessProjectiveShift.input_scope
#print axioms OMA.WitnessProjectiveShift.marks_checked
#print axioms OMA.WitnessProjectiveShift.direction_on
#print axioms OMA.WitnessProjectiveShift.no_duplicate_shape
#print axioms OMA.WitnessProjectiveShift.checked_controls
#print axioms OMA.WitnessProjectiveShift.checked_catalogue
#print axioms OMA.WitnessProjectiveShift.no_lift

#print axioms OMA.WitnessProjectiveShift.no_physical_lift
#print axioms OMA.WitnessProjectiveShift.counts
