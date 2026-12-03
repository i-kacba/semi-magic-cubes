import WitnessFourArmJoin
import WitnessMovingHalfBands

/-! A donor from the archive outside the marked subgroup on the second gap. -/

namespace OMA.WitnessFourArmJoin

open WeierstrassCurve
open OMA.WitnessMovingEdgeTwists (encode)
open OMA.WitnessCubeClassJoin (cubeRat)
open OMA.WitnessBandCosetJoin (outside_marks)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (curve coords)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg redHom redP_some_int equation_c)

def control : Trial :=
  ⟨17540947748/2154519,6896272585830104140/171752228490357,708,2354,
    3995199265066419517370604666359/10001174042562580359⟩

def oldPivotRoot : ℚ := 17404190264/2154519

def oldTrial := OMA.WitnessMovingHalfBands.trial 2 (1,0,(1,-1))

theorem origin_checked :
    (oldTrial.map (fun t => (t.h.q.2,t.col.2,t.h.p.1,t.h.r.1,t.h.q.1))) =
      some (control.a,control.b,control.c,control.d,oldPivotRoot) := by
  decide +kernel

theorem control_checked :
    control.pivot ≠ oldPivotRoot^3 ∧ control.positiveDistinct=true ∧
    control.atCell 1 1=5199^3 ∧ control.atCell 2 1=5351^3 ∧
    control.values.countP cubeRat=6 ∧
    cubeRat (control.atCell 0 0)=false ∧ cubeRat (control.atCell 1 2)=false ∧
    cubeRat (control.atCell 2 2)=false := by
  decide +kernel

def gap : ℚ := control.d^3-control.c^3
def coefficient : ℚ := -432*gap^2
abbrev E := (curve coefficient).toAffine

def roots : Fin 3 → ℚ × ℚ :=
  ![(control.c,control.d),(2344,2946),(5199,5351)]
def mark (i : Fin 3) : ℚ × ℚ := encode gap (roots i)

theorem marked_gaps (i : Fin 3) : (roots i).2^3-(roots i).1^3=gap := by
  fin_cases i <;> decide +kernel

theorem smooth : (curve coefficient).Δ≠0 := by decide +kernel

theorem on_curve (i : Fin 3) : (mark i).2^2=(mark i).1^3+coefficient := by
  fin_cases i <;> decide +kernel

noncomputable def generator (i : Fin 3) : E.Point :=
  .some _ _ ((Affine.equation_iff_nonsingular_of_Δ_ne_zero smooth).mp (equation_c (on_curve i)))

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem good : Good 29 coefficient (coefficient:ZMod 29) := by
  refine ⟨?_,rfl,?_,?_,?_⟩ <;> decide +kernel

def reduction : Fin 3 → Option (ℕ × ℕ) :=
  ![some (22,9),some (22,20),some (7,10)]

theorem reduces (i : Fin 3) : coords (redHom good (generator i))=reduction i := by
  have intX : Intg 29 (mark i).1 := by fin_cases i <;> decide +kernel
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP good (generator i))=_
  unfold generator
  rw [redP_some_int good _ intX]
  change some (((mark i).1 : ZMod 29).val,((mark i).2 : ZMod 29).val) = reduction i
  fin_cases i <;> decide +kernel

theorem donor_outside (n j : ℤ) : generator 2 ≠ n • generator 0+j • generator 1 :=
  outside_marks (by decide) good (reduces 0) (reduces 1) (reduces 2)
    (m := 15) (n := 15) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n j

end OMA.WitnessFourArmJoin

#print axioms OMA.WitnessFourArmJoin.origin_checked
#print axioms OMA.WitnessFourArmJoin.control_checked
#print axioms OMA.WitnessFourArmJoin.donor_outside
