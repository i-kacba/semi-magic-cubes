import WitnessDiagonalGapMWSieveCertified

/-! Fixed second coefficients on the rank-two fiber, and a positive control. -/

namespace OMA.WitnessDiagonalGapMWSieve

open OMA.WitnessDiagonalRatios (fromRect)
open OMA.WitnessFixedDiagonalGapRatio (OnCurve PositiveEight add gapRatio mark torsion passes
  passes_cube)

def rankSeed := fromRect 17 54 225 226
def h₂ : ℚ := gapRatio rankSeed
def P₂ : ℚ × ℚ := (103/36,2107/396)
def offsets : List ℤ := [-2,-1,1,2]

def rankPlans : List (List (ℕ × ℕ × ℕ)) :=
  [[(19,2,2),(331,6,3),(277,18,3),(1153,24,4),(1459,24,1),(31,16,2),(367,96,2)],
   [(19,2,2),(331,6,3),(1459,24,4),(1033,48,2),(1423,32,2)],
   [(19,2,2),(331,6,3),(1153,24,4),(1459,24,1)],
   [(19,2,2),(331,6,3),(643,30,5),(61,30,1),(13,10,1),(1087,15,1),
    (277,18,3),(67,40,4),(421,40,1)]]

def rankPlace (j : ℤ) (p m : ℕ) : Place :=
  let l := atPlace rankSeed p m
  let q := redPoint p (residue p P₂.1) (residue p (if j<0 then -P₂.2 else P₂.2))
  {l with offset := (List.range j.natAbs).foldl (fun R _ => l.advance R q) none}

def rankPlaces (i : Fin 4) : List (Place × ℕ) :=
  rankPlans[i.val]!.map (fun (p,m,d) => (rankPlace offsets[i.val]! p m,d))

def rankPeriod (i : Fin 4) : ℕ := (plan 1 [0] false (rankPlaces i)).1

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem rank_marks : h₂=9/11 ∧ OnCurve h₂ (mark rankSeed) ∧ OnCurve h₂ P₂ := by
  decide +kernel

theorem rank_verified : ∀ i : Fin 4, valid 1 (rankPlaces i) ∧
    (rankPlaces i).all (fun (l,_) => verifiedPlace rankSeed l &&
      decide (P₂.1.den%l.p≠0 ∧ P₂.2.den%l.p≠0))=true ∧
    0<rankPeriod i ∧ ∀ l ∈ rankPlaces i, l.1.order ∣ rankPeriod i := by
  decide +kernel

theorem rank_moduli : (List.ofFn rankPeriod)=[288,96,24,360] := by decide +kernel

theorem rank_empty : ∀ i : Fin 4, ∀ tr : Bool,
    (plan 1 [0] tr (rankPlaces i)).2=[] := by decide +kernel

theorem rank_no_signed_class (i : Fin 4) (tr : Bool) (n : ℤ) :
    ¬ ∀ l ∈ rankPlaces i, (n%(l.1.order:ℤ)).toNat ∈ l.1.classes tr := by
  have ver := rank_verified i
  refine no_signed_of ver.2.2.1 ver.2.2.2 (fun n h => ?_) n
  have hit := (sieve_exact tr (rankPlaces i) ver.1 n).2 h
  simp only [rank_empty,List.not_mem_nil] at hit

def signedMultiple (P : ℚ × ℚ) (n : ℤ) : Option (ℚ × ℚ) :=
  let base := if n<0 then (P.1,-P.2) else P
  (List.range n.natAbs).foldl (fun R _ => add h₂ R (some base)) none

def rankPoint (n j : ℤ) (tr : Bool) : Option (ℚ × ℚ) :=
  let R := add h₂ (signedMultiple (mark rankSeed) n) (signedMultiple P₂ j)
  if tr then add h₂ R (some (torsion h₂)) else R

def rankTrials : List (ℤ × Bool) :=
  (List.range 13).flatMap (fun n : ℕ => [((n:ℤ)-6,false),((n:ℤ)-6,true)])

theorem rank_trials_exact (n : ℤ) (tr : Bool) :
    (n,tr) ∈ rankTrials ↔ -6≤n ∧ n≤6 := by
  unfold rankTrials
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hm⟩
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
    rcases hm with hm | hm <;> have he := hm.1 <;> omega
  · rintro ⟨hl,hu⟩
    refine ⟨(n+6).toNat,List.mem_range.mpr (by omega),?_⟩
    have he : (((n+6).toNat:ℤ)-6)=n := by omega
    rw [he]
    cases tr <;> simp

def physical (j : ℤ) (w : ℤ × Bool) : Bool :=
  match rankPoint w.1 j w.2 with
  | none => false
  | some (u,v) => decide (0<u ∧ 0<v ∧ PositiveEight (signedLift h₂ u v))

theorem rank_box_counts :
    offsets.map (fun j => (rankTrials.filter (physical j)).length)=[6,5,6,5] := by
  decide +kernel

def control := (rankPoint 2 2 false).getD (0,0)
def controlLift := signedLift h₂ control.1 control.2

theorem physical_control : 0<control.1 ∧ 0<control.2 ∧ PositiveEight controlLift := by
  decide +kernel

theorem control_local_trace :
    let ls := rankPlaces ⟨3,by decide⟩
    (ls.take 5).map (fun l => (l.1.p,(l.1.classes false).contains (2%l.1.order))) =
      [(19,true),(331,true),(643,true),(61,true),(13,false)] := by
  decide +kernel

theorem control_noncube : ¬ ∃ z : ℚ, z^3=controlLift.ninth := by
  rintro ⟨z,hz⟩
  have test : passes controlLift.ninth=false := by decide +kernel
  have hc := passes_cube z
  rw [hz,test] at hc
  cases hc

theorem control_sums :
    (∀ i, ∑ j, controlLift.cells i j=(∑ j, controlLift.cells 0 j)) ∧
    (∀ j, ∑ i, controlLift.cells i j=(∑ i, controlLift.cells 0 i)) ∧
    (∑ j, controlLift.cells 0 j)=(∑ i, controlLift.cells i 0) := by
  refine ⟨?_,?_,by decide +kernel⟩ <;> intro i <;> fin_cases i <;> decide +kernel

end OMA.WitnessDiagonalGapMWSieve

#print axioms OMA.WitnessDiagonalGapMWSieve.rank_marks
#print axioms OMA.WitnessDiagonalGapMWSieve.rank_verified
#print axioms OMA.WitnessDiagonalGapMWSieve.rank_moduli
#print axioms OMA.WitnessDiagonalGapMWSieve.rank_empty
#print axioms OMA.WitnessDiagonalGapMWSieve.rank_no_signed_class
#print axioms OMA.WitnessDiagonalGapMWSieve.rank_trials_exact
#print axioms OMA.WitnessDiagonalGapMWSieve.rank_box_counts
#print axioms OMA.WitnessDiagonalGapMWSieve.physical_control
#print axioms OMA.WitnessDiagonalGapMWSieve.control_local_trace
#print axioms OMA.WitnessDiagonalGapMWSieve.control_noncube
#print axioms OMA.WitnessDiagonalGapMWSieve.control_sums
