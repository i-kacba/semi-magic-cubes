import WitnessFixedStepTriples

/-! The 3P–5P pencil and the conics obtained by releasing one ordinary step. -/

namespace OMA.WitnessRelaxedSteps

open OMA.WitnessFixedStepTriples
open OMA.WitnessCubeClassJoin (Point cubeRat cubeRat_of_cube)
open OMA.WitnessAnchoredOrbit (flip)
open OMA.WitnessRankTwoGap (secant)

def seed : Strip := ⟨(119,168),(222,241),(378,385)⟩

def endpoint (useFive : Bool) : Strip :=
  let n := if useFive then 5 else 3
  (((move seed).find? fun e => e.1 == n).map Prod.snd).getD seed

def profile (h k a b : ℚ) : ℚ := h*(3*a^2+h^2)-k*(3*b^2+k^2)

def cross (h k a b u v : ℚ) : ℚ := 6*(h*a*u-k*b*v)+2*(h^3-k^3)

theorem homogeneous_pencil (h k a b u v s t : ℚ)
    (ha : profile h k a b=0) (hb : profile h k u v=0) :
    profile ((s+t)*h) ((s+t)*k) (s*a+t*u) (s*b+t*v) =
      (s+t)*s*t*cross h k a b u v := by
  unfold profile cross at *
  linear_combination ((s+t)*s^2)*ha+((s+t)*t^2)*hb

def sums (s : Strip) : Point := (sumRoots s.first,sumRoots s.middle)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem endpoint_data :
    steps (endpoint false) = [49,19,7] ∧ steps (endpoint true) = [49,19,7] ∧
    valid (endpoint false) = true ∧ valid (endpoint true) = true ∧
    profile 49 19 (sums (endpoint false)).1 (sums (endpoint false)).2 = 0 ∧
    profile 49 19 (sums (endpoint true)).1 (sums (endpoint true)).2 = 0 ∧
    cross 49 19 (sums (endpoint false)).1 (sums (endpoint false)).2
      (sums (endpoint true)).1 (sums (endpoint true)).2 ≠ 0 := by
  decide +kernel

theorem pencil_only_endpoints {s t : ℚ} (hn : s+t≠0)
    (h : profile ((s+t)*49) ((s+t)*19)
      (s*(sums (endpoint false)).1+t*(sums (endpoint true)).1)
      (s*(sums (endpoint false)).2+t*(sums (endpoint true)).2) = 0) : s=0 ∨ t=0 := by
  rw [homogeneous_pencil _ _ _ _ _ _ _ _ endpoint_data.2.2.2.2.1
      endpoint_data.2.2.2.2.2.1] at h
  have hs : (s+t)*s*t=0 := (mul_eq_zero.mp h).resolve_right endpoint_data.2.2.2.2.2.2
  rcases mul_eq_zero.mp hs with z | z
  · exact Or.inl ((mul_eq_zero.mp z).resolve_left hn)
  · exact Or.inr z

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem different_gap_class :
    ¬ ∃ r : ℚ, r^3=gap (endpoint false).first/gap (endpoint true).first := by
  have h : cubeRat (gap (endpoint false).first/gap (endpoint true).first) = false := by
    decide +kernel
  rintro ⟨r,hr⟩
  rw [←hr,cubeRat_of_cube] at h
  cases h

structure Choice where
  lane : Lane
  useFive : Bool
  weight : ℚ
  deriving DecidableEq

def weights : List ℚ := [1/2,1/3]

def scope : List Choice :=
  lanes.flatMap fun l => [false,true].flatMap fun b => weights.map fun w => ⟨l,b,w⟩

theorem scope_exact {c : Choice} : c ∈ scope ↔ c.lane ∈ lanes ∧ c.weight ∈ weights := by
  rcases c with ⟨l,b,w⟩
  cases b <;> simp [scope,List.mem_flatMap,List.mem_map]

def conic (c : Choice) : Option (Point × Point) :=
  let left := endpoint c.useFive
  let right := endpoint (!c.useFive)
  let i := c.lane.lo
  let j := c.lane.hi
  let h := step (left.at i)
  let k := step (left.at j)
  let a := sumRoots (left.at i)
  let b := sumRoots (left.at j)
  let u := sumRoots (right.at i)
  let v := sumRoots (right.at j)
  let m₀ := (v-b)/(u-a)
  let m := m₀+c.weight*(h*a/(k*b)-m₀)
  let lead := h-k*m^2
  if u=a ∨ k*b=0 ∨ lead=0 then none else
    let d := -2*(h*a-k*b*m)/lead
    let A := a+d
    let B := b+m*d
    if h<A ∧ k<B ∧ (A,B)≠(a,b) ∧ (A,B)≠(u,v) then
      some (((A-h)/2,(A+h)/2),((B-k)/2,(B+k)/2))
    else none

def sorted (p q r : Point) : Strip :=
  let (a,b) := if p.1<q.1 then (p,q) else (q,p)
  if r.1<a.1 then ⟨r,a,b⟩ else if r.1<b.1 then ⟨a,r,b⟩ else ⟨a,b,r⟩

def reversePoint (p : Point) : Point := (p.2,p.1)

def signedThirds (p q : Point) : List Point :=
  [q,flip q].flatMap fun w => (secant (1,1) p w).toList.flatMap fun z => [z,flip z]

theorem thirds_cover {p q w z : Point} (hs : w=q ∨ w=flip q)
    (h : secant (1,1) p w=some z) : z ∈ signedThirds p q ∧ flip z ∈ signedThirds p q := by
  have hw : w ∈ [q,flip q] := by simpa using hs
  constructor <;> simp only [signedThirds,List.mem_flatMap] <;> exact ⟨w,hw,by simp [h]⟩

def fresh (s : Strip) : Bool :=
  valid s && distinctScale s (endpoint false) && distinctScale s (endpoint true)

def generated (c : Choice) : List Strip :=
  (conic c).toList.flatMap fun (p,q) =>
    ((signedThirds (reversePoint p) (reversePoint q)).map fun r =>
      sorted p q (reversePoint r)).filter fresh

def candidateStrips : List Strip := scope.flatMap generated

theorem generated_cover {c : Choice} {p q r : Point} (hc : c ∈ scope)
    (hp : conic c=some (p,q)) (hr : r ∈ signedThirds (reversePoint p) (reversePoint q))
    (hf : fresh (sorted p q (reversePoint r)) = true) :
    sorted p q (reversePoint r) ∈ candidateStrips := by
  apply List.mem_flatMap.mpr
  refine ⟨c,hc,?_⟩
  simp only [generated,hp,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.mem_filter,List.mem_map]
  exact ⟨⟨r,hr,rfl⟩,hf⟩

end OMA.WitnessRelaxedSteps

#print axioms OMA.WitnessRelaxedSteps.homogeneous_pencil
#print axioms OMA.WitnessRelaxedSteps.endpoint_data
#print axioms OMA.WitnessRelaxedSteps.pencil_only_endpoints
#print axioms OMA.WitnessRelaxedSteps.different_gap_class
#print axioms OMA.WitnessRelaxedSteps.scope_exact
#print axioms OMA.WitnessRelaxedSteps.thirds_cover
#print axioms OMA.WitnessRelaxedSteps.generated_cover
