import WitnessTwoShiftBand
import WitnessTransposedSecants

/-! The saved seed and a rational translate whose denominator is coprime to H. -/

namespace OMA.WitnessTwoShiftBand

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (cubeRat cubeRat_pow third value)
open OMA.WitnessTransposedSecants (Rows Aligned gap offset admissible square total six_sums)

def rowSetup : Rows := ⟨59,60,186,3,22,184⟩

theorem row_setup : Aligned rowSetup ∧ gap rowSetup=(H:ℚ) ∧ offset rowSetup=(K:ℚ) := by
  decide +kernel

def picked : Point := (8859/386,4387/386)

theorem secant_exact : third (1,1) (60,59) (-3,-22)=some picked := by
  decide +kernel

theorem control_data :
    value (1,1) picked=(H:ℚ) ∧ admissible rowSetup picked ∧
      picked.1.den=386 ∧ picked.2.den=386 ∧ Nat.Coprime 386 H ∧
      cubeRat (WitnessTransposedSecants.forced rowSetup picked)=false := by
  decide +kernel

theorem control_sums :
    (∀ i, ∑ j, square rowSetup picked i j=total rowSetup picked) ∧
    (∀ j, ∑ i, square rowSetup picked i j=total rowSetup picked) :=
  six_sums row_setup.1 (control_data.1.trans row_setup.2.1.symm)

theorem control_noncube : ¬ ∃ z : ℚ, z^3=WitnessTransposedSecants.forced rowSetup picked := by
  rintro ⟨z,hz⟩
  have h := control_data.2.2.2.2.2
  rw [← hz,cubeRat_pow] at h
  contradiction

def RequiresGapPrime : Prop :=
  ∀ p : Point, value (1,1) p=(H:ℚ) → admissible rowSetup p → ¬ p.2.den.Coprime H

theorem gap_prime_false : ¬ RequiresGapPrime := by
  intro h
  obtain ⟨hg,ha,_,hd,hcop,_⟩ := control_data
  exact h picked hg ha (by simpa [hd] using hcop)

end OMA.WitnessTwoShiftBand

#print axioms OMA.WitnessTwoShiftBand.row_setup
#print axioms OMA.WitnessTwoShiftBand.secant_exact
#print axioms OMA.WitnessTwoShiftBand.control_data
#print axioms OMA.WitnessTwoShiftBand.control_sums
#print axioms OMA.WitnessTwoShiftBand.control_noncube
#print axioms OMA.WitnessTwoShiftBand.gap_prime_false
