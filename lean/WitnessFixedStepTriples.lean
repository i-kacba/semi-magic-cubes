import WitnessCubeClassJoin
import WitnessCommonProduct

/-! Fixed ordinary steps of three representations, followed by an independent shift. -/

namespace OMA.WitnessFixedStepTriples

open OMA.WitnessCommonProduct (sqrt?)
open OMA.WitnessCubeClassJoin (Point cubeRat cubeRat_of_cube)
open OMA.WitnessAnchoredOrbit (flip)
open OMA.WitnessRankTwoGap (secant)

structure Strip where
  first : Point
  middle : Point
  last : Point
  deriving DecidableEq

def Strip.at (s : Strip) (i : Fin 3) : Point := ![s.first,s.middle,s.last] i

def roots (s : Strip) : List ℚ :=
  [s.first.1,s.first.2,s.middle.1,s.middle.2,s.last.1,s.last.2]

def origin : List Strip :=
  [⟨(119,168),(222,241),(378,385)⟩,
   ⟨(4,151),(41,152),(617,620)⟩,
   ⟨(27,152),(100,165),(480,485)⟩]

def step (p : Point) : ℚ := p.2-p.1
def sumRoots (p : Point) : ℚ := p.1+p.2
def gap (p : Point) : ℚ := p.2^3-p.1^3
def steps (s : Strip) : List ℚ := [step s.first,step s.middle,step s.last]

theorem gap_identity (p : Point) : 4*gap p=step p*(3*sumRoots p^2+step p^2) := by
  unfold gap step sumRoots
  ring

def valid (s : Strip) : Bool :=
  decide ((roots s).Nodup ∧ 0 < s.first.1 ∧ s.first.1 < s.middle.1 ∧
    s.middle.1 < s.last.1 ∧ s.first.1<s.first.2 ∧ s.middle.1<s.middle.2 ∧
    s.last.1<s.last.2 ∧ gap s.first=gap s.middle ∧ gap s.first=gap s.last)

def add (a b : ℚ) (p q : Point) : Option Point :=
  let (x,y) := p
  let (z,w) := q
  if x=z ∧ (y≠w ∨ y=0) then none else
    let m := if x=z then (3*x^2-2*(a+b)*x+a*b)/(2*y) else (w-y)/(z-x)
    let u := m^2+a+b-x-z
    some (u,m*(x-u)-y)

def marks (a b : ℚ) (p : Point) : List (ℕ × Point) :=
  (do
    let d ← add a b p p
    let t ← add a b p d
    pure (3,t)).toList ++
  (do
    let d ← add a b p p
    let t ← add a b p d
    let f ← add a b d t
    pure (5,f)).toList

def recover (x c k h : ℚ) : Option Point := do
  let t ← sqrt? ((x-c)/(k*h))
  if h<t then some ((t-h)/2,(t+h)/2) else none

def move (s : Strip) : List (ℕ × Strip) :=
  let h0 := step s.first
  let h1 := step s.middle
  let h2 := step s.last
  let k := h0*h1*h2
  let a := k*(h1^3-h0^3)/3
  let b := k*(h2^3-h0^3)/3
  let p := (k*h0*(sumRoots s.first)^2,k^2*sumRoots s.first*sumRoots s.middle*sumRoots s.last)
  (marks a b p).filterMap fun (n,(x,_)) => do
    let l ← recover x 0 k h0
    let m ← recover x a k h1
    let r ← recover x b k h2
    pure (n,⟨l,m,r⟩)

def distinctScale (p q : Strip) : Bool :=
  (roots p).map (fun r => r/p.first.1) != (roots q).map (fun r => r/q.first.1)

def moved : List Strip := origin.flatMap fun s => (move s).map Prod.snd

def moveOK (s : Strip) : Bool :=
  valid s && (move s).all fun (_,t) =>
    valid t && decide (steps s=steps t) && !(cubeRat (gap t.first/gap s.first))

structure Lane where
  lo : Fin 3
  hi : Fin 3
  hole : Fin 3
  deriving DecidableEq

def lanes : List Lane := [⟨0,1,2⟩,⟨0,2,1⟩,⟨1,2,0⟩]

theorem lane_covered : ∀ i j k : Fin 3, i<j → k≠i → k≠j → (⟨i,j,k⟩ : Lane) ∈ lanes := by
  decide +kernel

def lowerMark (s : Strip) (l : Lane) : Point := ((s.at l.hi).1,(s.at l.lo).1)
def upperMark (s : Strip) (l : Lane) : Point := ((s.at l.hi).2,(s.at l.lo).2)

def points (s : Strip) (l : Lane) : List Point :=
  let p := lowerMark s l
  let q := upperMark s l
  ([q,flip q].flatMap fun r => (secant (1,1) p r).toList.flatMap fun w => [w,flip w]).eraseDups

theorem covers {s : Strip} {l : Lane} {p q : Point}
    (right : p=upperMark s l ∨ p=flip (upperMark s l))
    (sec : secant (1,1) (lowerMark s l) p=some q) :
    q ∈ points s l ∧ flip q ∈ points s l := by
  have hr : p ∈ [upperMark s l,flip (upperMark s l)] := by simpa using right
  constructor <;>
    simp only [points,List.mem_eraseDups,List.mem_flatMap] <;>
    exact ⟨p,hr,by simp [sec]⟩

def translation (s : Strip) (l : Lane) (p : Point) : ℚ := p.2^3-(s.at l.lo).1^3
def ninth (s : Strip) (l : Lane) (p : Point) : ℚ := (s.at l.hole).1^3 + translation s l p
def eight (s : Strip) (p : Point) : List ℚ := roots s ++ [p.2,p.1]

def eligible (s : Strip) (l : Lane) (p : Point) : Prop :=
  let t := translation s l p
  let n := ninth s l p
  t ≠ 0 ∧ t ≠ gap s.first ∧ 0<p.1 ∧ 0<p.2 ∧ 0<n ∧ (eight s p).Nodup ∧
    n ∉ (eight s p).map (·^3)

instance (s : Strip) (l : Lane) (p : Point) : Decidable (eligible s l p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def rejects (s : Strip) : Bool :=
  lanes.all fun l => (points s l).all fun p => !(decide (eligible s l p) && cubeRat (ninth s l p))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem marks_checked : origin.map (fun s => gap s.first) = [3056473,3442887,3492125] ∧
    origin.all moveOK = true ∧
    moved.Nodup ∧ moved.all (fun s => (origin ++ moved.erase s).all (distinctScale s)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : moved.all rejects = true := by decide +kernel

theorem no_completion {s : Strip} (hs : s ∈ moved) {l : Lane} (hl : l ∈ lanes)
    {p : Point} (hp : p ∈ points s l) (he : eligible s l p) :
    ¬ ∃ x : ℚ, x^3=ninth s l p := by
  intro ⟨x,hx⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked s hs) l hl) p hp
  rw [←hx,decide_eq_true he,cubeRat_of_cube] at h
  cases h

def report (s : Strip) : ℕ := (lanes.map fun l => ((points s l).filter (fun p => decide (eligible s l p))).length).sum

def squareValues (s : Strip) (l : Lane) (p : Point) : Fin 3 → Fin 3 → ℚ :=
  let a := s.at l.lo
  let b := s.at l.hi
  let c := s.at l.hole
  ![![p.1^3,a.2^3,c.1^3],
    ![a.1^3,ninth s l p,b.2^3],
    ![c.2^3,b.1^3,p.2^3]]

theorem moved_exact {s : Strip} : s ∈ moved ↔ ∃ t ∈ origin, ∃ n, (n,s) ∈ move t := by
  simp [moved]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem counts : origin.map (fun s => (move s).map Prod.fst) = [[3,5],[],[]] ∧
    moved.map report = [3,3] := by decide +kernel

end OMA.WitnessFixedStepTriples

#print axioms OMA.WitnessFixedStepTriples.gap_identity
#print axioms OMA.WitnessFixedStepTriples.covers
#print axioms OMA.WitnessFixedStepTriples.lane_covered
#print axioms OMA.WitnessFixedStepTriples.marks_checked
#print axioms OMA.WitnessFixedStepTriples.checked
#print axioms OMA.WitnessFixedStepTriples.no_completion
#print axioms OMA.WitnessFixedStepTriples.moved_exact
#print axioms OMA.WitnessFixedStepTriples.counts
