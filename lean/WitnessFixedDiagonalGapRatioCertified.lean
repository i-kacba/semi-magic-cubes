import WitnessFixedDiagonalGapRatioTorsion
import WitnessDiagonalRatiosCertified

/-! Complete eight-seed roster and local exclusions for the moving sums. -/

namespace OMA.WitnessFixedDiagonalGapRatio

open OMA.WitnessDiagonalRatios (Seed fromRect)
open OMA.WitnessMovingWeight (cubeResidue cubeResidue_of_cube)

def seeds : List Seed :=
  fromRect 3449 4878 11112 11311 :: fromRect 365 522 1272 1291 ::
    OMA.WitnessDiagonalRatios.seeds

def moduli : List ℕ :=
  [7,9,13,19,31,37,43,61,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223]

def passes (x : ℚ) : Bool :=
  moduli.all (fun p => cubeResidue p x.num && cubeResidue p x.den)

theorem passes_cube (z : ℚ) : passes (z^3)=true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hp₀ : p≠0 := by
    intro he
    subst p
    exact (by decide : 0 ∉ moduli) hp
  simp [Rat.num_pow,Rat.den_pow,Nat.cast_pow,cubeResidue_of_cube hp₀]

theorem cube_scales {g : Lift} (hk : g.k≠0) {z : ℚ} (hz : z^3=g.ninth) :
    (z*(2*g.k))^3=g.scaled := by
  rw [mul_pow,hz]
  unfold Lift.ninth
  rw [div_mul_cancel₀ _ (pow_ne_zero 3 (mul_ne_zero (by norm_num) hk))]

def regular (h : ℚ) (p : Point) : Prop := OnCurve h p ∧ p.1≠0 ∧ c h p.1≠0
instance (h : ℚ) (p : Point) : Decidable (regular h p) := by unfold regular; infer_instance

def checked (s : Seed) : Option Point → Bool
  | none => false
  | some p =>
    let g := decode (gapRatio s) p
    decide (regular (gapRatio s) p) &&
      (if physicalWindow g then decide (PositiveEight g) && !passes g.scaled else true)

def inWindow (s : Seed) : Option Point → Bool
  | none => false
  | some p => decide (physicalWindow (decode (gapRatio s) p))

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem seed_checks :
    seeds.length=8 ∧
      seeds.all (fun s => decide (s.OnConic ∧ 0<gapRatio s ∧ gapRatio s<1 ∧
        OnCurve (gapRatio s) (mark s)))=true ∧ (seeds.map gapRatio).Nodup := by decide +kernel

theorem all_checked : seeds.all (fun s => (orbit s).all (checked s))=true := by
  decide +kernel

theorem counts :
    seeds.map (fun s => (orbit s).length)=List.replicate 8 10 ∧
      seeds.map (fun s => ((orbit s).filter (inWindow s)).length)=[4,4,3,4,5,5,4,4] := by
  decide +kernel

theorem orbit_regular {s : Seed} (hs : s ∈ seeds) {p : Point} (hp : some p ∈ orbit s) :
    regular (gapRatio s) p := by
  have he := List.all_eq_true.mp (List.all_eq_true.mp all_checked s hs) (some p) hp
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp he).1

theorem no_completion {s : Seed} (hs : s ∈ seeds) {p : Point} (hp : some p ∈ orbit s)
    (hw : physicalWindow (decode (gapRatio s) p)) :
    ¬ ∃ z : ℚ, z^3=(decode (gapRatio s) p).ninth := by
  rintro ⟨z,hz⟩
  let g := decode (gapRatio s) p
  have he := List.all_eq_true.mp (List.all_eq_true.mp all_checked s hs) (some p) hp
  have hbad : passes g.scaled=false := by
    simp [checked,g,hw] at he
    exact he.2.2
  have hcube := passes_cube (z*(2*g.k))
  rw [cube_scales (show g.k≠0 from hw.2.2.2.1.ne') hz,hbad] at hcube
  cases hcube

def controlSeed : Seed := fromRect 9 16 33 34
def controlBefore : Lift := decode (gapRatio controlSeed) ((word controlSeed 1 false).getD (0,0))
def controlAfter : Lift := decode (gapRatio controlSeed) ((word controlSeed 3 true).getD (0,0))

theorem control_pair :
    controlSeed ∈ seeds ∧
    PositiveEight controlBefore ∧ PositiveEight controlAfter ∧
    controlBefore.b/controlBefore.t=17/25 ∧ controlAfter.b/controlAfter.t=17/25 ∧
    controlBefore.μ=49/43 ∧ controlAfter.μ=6471325/6178279 ∧
    controlBefore.μ≠controlAfter.μ := by decide +kernel

theorem control_residues :
    let w := controlBefore.ninth
    let z := controlAfter.ninth
    w.den%61≠0 ∧ z.den%61≠0 ∧
    w.num%61=(58*(w.den:ℤ))%61 ∧ z.num%61=(48*(z.den:ℤ))%61 ∧
    cubeResidue 61 58=true ∧ cubeResidue 61 48=false := by decide +kernel

def EqualSums (g : Lift) : Prop :=
  (∀ i, ∑ j, g.cells i j=(∑ j, g.cells 0 j)) ∧
  (∀ j, ∑ i, g.cells i j=(∑ j, g.cells 0 j))

theorem control_sums : EqualSums controlBefore ∧ EqualSums controlAfter := by
  unfold EqualSums
  constructor <;> constructor <;> intro i <;> fin_cases i <;> decide +kernel

end OMA.WitnessFixedDiagonalGapRatio

#print axioms OMA.WitnessFixedDiagonalGapRatio.passes_cube
#print axioms OMA.WitnessFixedDiagonalGapRatio.cube_scales
#print axioms OMA.WitnessFixedDiagonalGapRatio.seed_checks
#print axioms OMA.WitnessFixedDiagonalGapRatio.all_checked
#print axioms OMA.WitnessFixedDiagonalGapRatio.counts
#print axioms OMA.WitnessFixedDiagonalGapRatio.orbit_regular
#print axioms OMA.WitnessFixedDiagonalGapRatio.no_completion
#print axioms OMA.WitnessFixedDiagonalGapRatio.control_pair
#print axioms OMA.WitnessFixedDiagonalGapRatio.control_residues
#print axioms OMA.WitnessFixedDiagonalGapRatio.control_sums
