import WitnessDiagonalGapMWRefineCertified

/-! Positive representatives on both torsion labels and their distinct local failures. -/

namespace OMA.WitnessDiagonalGapMWRefine

open OMA.WitnessDiagonalGapMWLattice
open OMA.WitnessFixedDiagonalGapRatio (gapRatio mark add torsion OnCurve Lift PositiveEight
  passes passes_cube)
open OMA.WitnessDiagonalGapMWSieve (signedLift)

def bothPlaces : List Row := rowsLow++lowExtra

def controlPlain : Word := (-3,20,false)
def controlTranslate : Word := (-35,29,true)

def binaryMultiple (h : ℚ) : ℕ → ℕ → Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | 0,_,_ => none
  | fuel+1,n,P =>
      if n=0 then none else if n=1 then P else
      let S := binaryMultiple h fuel (n/2) P
      let R := add h S S
      if n%2=0 then R else add h R P

def signed (h : ℚ) (P : ℚ × ℚ) (n : ℤ) : Option (ℚ × ℚ) :=
  binaryMultiple h (n.natAbs.log2+1) n.natAbs (some (if n<0 then (P.1,-P.2) else P))

def point (w : Word) : Option (ℚ × ℚ) :=
  let h := gapRatio first.seed
  let R := add h (signed h (mark first.seed) w.1) (signed h first.second w.2.1)
  if w.2.2 then add h R (some (torsion h)) else R

def grid (w : Word) : Lift :=
  let (u,v) := (point w).getD (0,0)
  signedLift (gapRatio first.seed) u v

def VerifiedGrid (w : Word) : Prop :=
  let R := (point w).getD (0,0)
  let g := grid w
  OnCurve (gapRatio first.seed) R ∧ 0<R.1 ∧ 0<R.2 ∧
    PositiveEight g ∧ SixSums g ∧ passes g.ninth=false

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem plain_grid : VerifiedGrid controlPlain := by
  unfold VerifiedGrid SixSums
  decide +kernel

theorem translated_grid : VerifiedGrid controlTranslate := by
  unfold VerifiedGrid SixSums
  decide +kernel

theorem ninth_noncube (w : Word) (hw : VerifiedGrid w) :
    ¬ ∃ z : ℚ, z^3=(grid w).ninth := by
  rintro ⟨z,hz⟩
  have h := passes_cube z
  have he : passes (grid w).ninth=false := hw.2.2.2.2.2
  rw [hz,he] at h
  cases h

theorem controls_trace :
    passesBox rowsLow controlPlain=true ∧ passesBox rowsLow controlTranslate=true ∧
    trace lowExtra controlPlain=[true,false] ∧ trace lowExtra controlTranslate=[false,false] := by
  decide +kernel

theorem controls_reduced :
    bothPlaces.all (fun r => decide
      (actualReduction r.left.p (point controlPlain)=computedReduction r controlPlain))=true ∧
    bothPlaces.all (fun r => decide
      (actualReduction r.left.p (point controlTranslate)=computedReduction r controlTranslate))=true := by
  decide +kernel

end OMA.WitnessDiagonalGapMWRefine

#print axioms OMA.WitnessDiagonalGapMWRefine.plain_grid
#print axioms OMA.WitnessDiagonalGapMWRefine.translated_grid
#print axioms OMA.WitnessDiagonalGapMWRefine.ninth_noncube
#print axioms OMA.WitnessDiagonalGapMWRefine.controls_trace
#print axioms OMA.WitnessDiagonalGapMWRefine.controls_reduced

