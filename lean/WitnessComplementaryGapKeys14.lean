import WitnessComplementaryGapKeys

/-! The two complementary difference rosters for saved seed 14. -/

namespace OMA.WitnessComplementaryGapKeys.Seed14

open OMA.WitnessComplementaryGapKeys
open OMA.WitnessTransposedSecants (Rows Aligned gap offset)

def H : ℕ := 203833
def J : ℕ := 1344896
def seed : Rows := ⟨95,102,134,23,60,116⟩

theorem aligned : Aligned seed ∧ gap seed = (H:ℚ) ∧ offset seed - gap seed = (J:ℚ) := by
  decide +kernel

def at6 : Case :=
  ⟨6,[(2,3),(3,3),(7,1),(37,1),(787,1)],[(2,10),(3,3),(7,1),(19,1),(79,1)],
    [(415,487)],[]⟩

def at1677 : Case :=
  ⟨1677,[(3,3),(7,1),(13,3),(37,1),(43,3),(787,1)],[(2,7),(3,3),(7,1),(13,3),(19,1),(43,3),(79,1)],
    [],[(606836,612524)]⟩

def at1918583 : Case :=
  ⟨1918583,[(7,1),(37,1),(197,3),(787,1),(9739,3)],[(2,7),(7,1),(19,1),(79,1),(197,3),(9739,3)],
    [(66661284,120178895)],[]⟩

def entries : List Case := [at6,at1677,at1918583]

theorem source_keys :
    (keys seed false = [6,1918583] ∨ keys seed false = [1918583,6]) ∧
      keys seed true = [1677] := by decide +kernel

#print axioms OMA.WitnessComplementaryGapKeys.Seed14.source_keys

theorem scope {d : ℕ} : d ∈ allKeys seed ↔ d ∈ entries.map Case.den := by
  rw [mem_allKeys]
  obtain ⟨hl,hr⟩ := source_keys
  rcases hl with hl | hl <;>
    simp [hl,hr,entries,at6,at1677,at1918583] <;> tauto

#print axioms OMA.WitnessComplementaryGapKeys.Seed14.scope

set_option maxHeartbeats 600000 in
theorem check6 : decide (Check H J at6) = true := by decide +kernel

#print axioms OMA.WitnessComplementaryGapKeys.Seed14.check6

set_option maxHeartbeats 600000 in
theorem check1677 : decide (Check H J at1677) = true := by decide +kernel

#print axioms OMA.WitnessComplementaryGapKeys.Seed14.check1677

set_option maxHeartbeats 600000 in
theorem check1918583 : decide (Check H J at1918583) = true := by decide +kernel

#print axioms OMA.WitnessComplementaryGapKeys.Seed14.check1918583

theorem checked : entries.all (fun c => decide (Check H J c)) = true := by
  simp [entries,check6,check1677,check1918583]

theorem no_completion {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : x.den ∈ allKeys seed) :
    ¬ ∃ S, (∀ i, ∑ j, grid seed (x^3) (y^3) (z^3) i j = S) ∧
      (∀ j, ∑ i, grid seed (x^3) (y^3) (z^3) i j = S) :=
  no_completion_on_keys (by decide) (by decide) aligned.1 aligned.2.1 aligned.2.2
    (fun _ hd => scope.mp hd) checked hx hy hz hd

end OMA.WitnessComplementaryGapKeys.Seed14

#print axioms OMA.WitnessComplementaryGapKeys.Seed14.aligned
#print axioms OMA.WitnessComplementaryGapKeys.Seed14.checked
#print axioms OMA.WitnessComplementaryGapKeys.Seed14.no_completion
