import WitnessMovingHalfBands

/-! The explicit half point and its class certificate for the archive-31 control. -/

namespace OMA.WitnessMovingHalfBands

open WeierstrassCurve
open OMA.WitnessBandCosetJoin
  (affineCoords affineCoords_injective affineCoords_nsmul affineCoords_add outside_marks)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (curve coords)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg redHom redP_some_int equation_c)

def controlB : ℚ := -432*(gap 1)^2
abbrev ControlE := (curve controlB).toAffine

theorem control_smooth : (curve controlB).Δ ≠ 0 := by decide +kernel

theorem control_on_curve (i : Fin 3) :
    (controlMark i).2^2=(controlMark i).1^3+controlB := by
  fin_cases i <;> decide +kernel

noncomputable def controlGenerator (i : Fin 3) : ControlE.Point :=
  .some _ _ ((Affine.equation_iff_nonsingular_of_Δ_ne_zero control_smooth).mp
    (equation_c (control_on_curve i)))

theorem control_coordinates (i : Fin 3) :
    affineCoords (controlGenerator i)=some (controlMark i) := rfl

theorem control_half :
    (2:ℕ) • controlGenerator 2=controlGenerator 0+controlGenerator 1 := by
  apply affineCoords_injective
  rw [affineCoords_nsmul (control_coordinates 2),affineCoords_add,
    control_coordinates,control_coordinates]
  decide +kernel

private instance : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem control_good : Good 31 controlB (controlB:ZMod 31) := by
  refine ⟨?_,rfl,?_,?_,?_⟩ <;> decide +kernel

def controlReduced : Fin 3 → Option (ℕ × ℕ) :=
  ![some (21,16),some (22,0),some (9,30)]

theorem control_reduces (i : Fin 3) :
    coords (redHom control_good (controlGenerator i))=controlReduced i := by
  have intX : Intg 31 (controlMark i).1 := by fin_cases i <;> decide +kernel
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP control_good
    (controlGenerator i))=_
  unfold controlGenerator
  rw [redP_some_int control_good _ intX]
  change some (((controlMark i).1 : ZMod 31).val,((controlMark i).2 : ZMod 31).val)
    = controlReduced i
  fin_cases i <;> decide +kernel

theorem control_new_class (n j : ℤ) :
    controlGenerator 2 ≠ n • controlGenerator 0+j • controlGenerator 1 :=
  outside_marks (by decide) control_good (control_reduces 0) (control_reduces 1)
    (control_reduces 2) (m := 6) (n := 2) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n j

end OMA.WitnessMovingHalfBands

#print axioms OMA.WitnessMovingHalfBands.control_half
#print axioms OMA.WitnessMovingHalfBands.control_new_class
