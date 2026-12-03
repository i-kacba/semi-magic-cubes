import WitnessFixedStepTriples

/-! The largest minimum primitive root in the six positive eight-cell trials. -/

namespace OMA.WitnessFixedStepTriples.Control

open OMA.WitnessCubeClassJoin (Point)

def seed : Strip := ⟨(119,168),(222,241),(378,385)⟩

def exampleStrip : Strip := ((move seed).find? fun e => e.1 == 5).map Prod.snd |>.getD seed
def exampleLane : Lane := ⟨0,1,2⟩
def examplePoint : Point :=
  ((points exampleStrip exampleLane).find? fun p => decide (eligible exampleStrip exampleLane p)).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem example_scope : exampleStrip ∈ moved ∧ exampleLane ∈ lanes ∧
    examplePoint ∈ points exampleStrip exampleLane ∧ eligible exampleStrip exampleLane examplePoint := by
  decide +kernel

theorem forced_noncube : ¬ ∃ x : ℚ, x^3=ninth exampleStrip exampleLane examplePoint :=
  no_completion example_scope.1 example_scope.2.1 example_scope.2.2.1 example_scope.2.2.2

def equalSums (g : Fin 3 → Fin 3 → ℚ) : Prop :=
  (∀ i, ∑ j, g i j = (∑ j, g 0 j)) ∧ (∀ j, ∑ i, g i j = (∑ j, g 0 j))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sums : equalSums (squareValues exampleStrip exampleLane examplePoint) := by
  constructor <;> intro i <;> fin_cases i <;> decide +kernel

def primitive (rs : List ℚ) : List ℕ :=
  let d := (rs.map Rat.den).foldl Nat.lcm 1
  let scaled := rs.map fun r => ((d:ℚ)*r).num.natAbs
  let g := scaled.foldl Nat.gcd 0
  scaled.map (· / g)

def minimum (s : Strip) (p : Point) : ℕ := ((primitive (eight s p)).min?).getD 0

def minima : List ℕ :=
  moved.flatMap fun s => lanes.flatMap fun l =>
    ((points s l).filter (fun p => decide (eligible s l p))).map (minimum s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem distinct_shapes : minima.length = 6 ∧ minima.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem primitive_size :
    10^196 ≤ minimum exampleStrip examplePoint ∧ minimum exampleStrip examplePoint < 10^197 ∧
    (primitive (eight exampleStrip examplePoint)).foldl Nat.gcd 0 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem extremal :
    moved.all (fun s => lanes.all fun l => (points s l).all fun p =>
      !decide (eligible s l p) || decide (minimum s p ≤ minimum exampleStrip examplePoint)) = true := by
  decide +kernel

end OMA.WitnessFixedStepTriples.Control

#print axioms OMA.WitnessFixedStepTriples.Control.example_scope
#print axioms OMA.WitnessFixedStepTriples.Control.forced_noncube
#print axioms OMA.WitnessFixedStepTriples.Control.sums
#print axioms OMA.WitnessFixedStepTriples.Control.primitive_size
#print axioms OMA.WitnessFixedStepTriples.Control.extremal
#print axioms OMA.WitnessFixedStepTriples.Control.distinct_shapes
