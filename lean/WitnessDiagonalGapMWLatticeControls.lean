import WitnessDiagonalGapMWLatticeCertified

/-! Exact positive controls and checks of their actual reductions. -/

namespace OMA.WitnessDiagonalGapMWLattice

open OMA.WitnessFixedDiagonalGapRatio (gapRatio mark add torsion PositiveEight Lift passes passes_cube)
open OMA.WitnessDiagonalGapMWSieve (signedLift RP redPoint residue)

def signedMultiple (h : ℚ) (P : ℚ × ℚ) (n : ℤ) : Option (ℚ × ℚ) :=
  let base := if n<0 then (P.1,-P.2) else P
  (List.range n.natAbs).foldl (fun R _ => add h R (some base)) none

def rationalPoint (f : Fiber) (w : Word) : Option (ℚ × ℚ) :=
  let h := gapRatio f.seed
  let R := add h (signedMultiple h (mark f.seed) w.1) (signedMultiple h f.second w.2.1)
  if w.2.2 then add h R (some (torsion h)) else R

def liftAt (f : Fiber) (w : Word) : Lift :=
  let (u,v) := (rationalPoint f w).getD (0,0)
  signedLift (gapRatio f.seed) u v

def positive (f : Fiber) (w : Word) : Bool :=
  match rationalPoint f w with
  | none => false
  | some (u,v) => decide (0<u ∧ 0<v ∧ PositiveEight (liftAt f w))

def firstControls : List Word := [(-6,4,false),(-5,5,true),(2,5,false),(1,7,true)]
def secondControl : Word := (2,-6,true)

def SixSums (g : Lift) : Prop :=
  (∀ i : Fin 3, ∑ j, g.cells i j=(∑ j, g.cells 0 j)) ∧
  (∀ j : Fin 3, ∑ i, g.cells i j=(∑ i, g.cells i 0)) ∧
  (∑ j, g.cells 0 j)=(∑ i, g.cells i 0)

def formalControls : List (Fiber × Word) :=
  firstControls.map (fun w => (first,w)) ++ [(second,secondControl)]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem first_positives :
    (boxAfter first firstRows).filter (positive first)=firstControls := by decide +kernel

theorem all_controls :
    ∀ q ∈ formalControls, positive q.1 q.2=true ∧ SixSums (liftAt q.1 q.2) ∧
      passes (liftAt q.1 q.2).ninth=false := by
  unfold SixSums
  decide +kernel

theorem control_noncube (q : Fiber × Word) (hq : q∈formalControls) :
    ¬ ∃ z : ℚ, z^3=(liftAt q.1 q.2).ninth := by
  rintro ⟨z,hz⟩
  have hc := passes_cube z
  rw [hz,(all_controls q hq).2.2] at hc
  cases hc

def actualReduction (p : ℕ) (R : Option (ℚ × ℚ)) : RP :=
  match R with
  | none => none
  | some (x,y) => if x.den%p=0 ∨ y.den%p=0 then none
    else redPoint p (residue p x) (residue p y)

def computedReduction (r : Row) (w : Word) : RP :=
  r.left.translate w.2.2 (r.left.advance (r.left.orbit (rem w.1 r.left.order))
    (r.right.orbit (rem w.2.1 r.right.order)))

theorem control_reductions :
    firstControls.all (fun w => (firstRows++extraRows).all (fun r =>
      decide (actualReduction r.left.p (rationalPoint first w)=computedReduction r w)))=true ∧
    (secondRows.take 9).all (fun r => decide
      (actualReduction r.left.p (rationalPoint second secondControl)=
        computedReduction r secondControl))=true := by
  decide +kernel

def trace (rs : List Row) (w : Word) : List Bool :=
  rs.map (fun r => r.localPass w.2.2 (rem w.1 r.left.order) (rem w.2.1 r.right.order))

theorem control_trace :
    firstControls.map (trace firstRows) = List.replicate 4 (List.replicate 5 true) ∧
    trace extraRows (-6,4,false)=[true,false] ∧
    firstControls.tail.map (trace (extraRows.take 1))=[[false],[false],[false]] ∧
    trace (secondRows.take 9) secondControl=(List.replicate 8 true)++[false] := by
  decide +kernel

end OMA.WitnessDiagonalGapMWLattice

#print axioms OMA.WitnessDiagonalGapMWLattice.first_positives
#print axioms OMA.WitnessDiagonalGapMWLattice.all_controls
#print axioms OMA.WitnessDiagonalGapMWLattice.control_noncube
#print axioms OMA.WitnessDiagonalGapMWLattice.control_reductions
#print axioms OMA.WitnessDiagonalGapMWLattice.control_trace

