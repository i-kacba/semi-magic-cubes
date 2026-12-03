import WitnessSingleSecantCosetsGeometry
import WitnessTranslatedHalfSecants

/-! R91: one reflected strip and the complete radius-three adjacent coset. -/

namespace OMA.WitnessSingleSecantCosets

open WeierstrassCurve
open OMA.WitnessMovingEdgeTwists (Pair encode decode arm)
open OMA.WitnessTranslatedHalfSecants (inverse signed)
open OMA.WitnessBandCosetJoin (affineCoords affineCoords_add affineCoords_zsmul
  outside_marks signedCalc words words_exact)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (curve coords)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg redHom redP_some_int equation_c)

def strip : Strip := ⟨1989,6318,4485,6942,29784339/1744,30263571/1744⟩
def D : ℤ := 82348059456
def donor : Pair := (416/3,13052/3)

def marks : Fin 3 → Pair := ![(strip.a,strip.d),(strip.b,strip.e),donor]
def marked (i : Fin 3) : Pair := encode D (marks i)
def coefficient : ℤ := -432*D^2
abbrev E := (curve (coefficient:ℚ)).toAffine

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem strip_checked :
    0 < strip.a ∧ strip.a < strip.b ∧ strip.a < strip.d ∧ strip.d < strip.u ∧
    strip.gap = (D:ℚ) ∧ strip.e^3-strip.d^3=strip.horizontal ∧
    strip.v^3-strip.u^3=strip.horizontal ∧
    signed (strip.a,strip.b) (inverse (strip.d,strip.e)) (strip.u,strip.v) := by
  decide +kernel

theorem strip_construction :
    arm (strip.a,strip.b) (strip.d,strip.e) (1,-1) = some (strip.u,strip.v) := by
  decide +kernel

theorem smooth : (curve (coefficient:ℚ)).Δ ≠ 0 := by decide +kernel

theorem on_curve (i : Fin 3) : (marked i).2^2=(marked i).1^3+(coefficient:ℚ) := by
  fin_cases i <;> decide +kernel

noncomputable def generator (i : Fin 3) : E.Point :=
  .some _ _ ((Affine.equation_iff_nonsingular_of_Δ_ne_zero smooth).mp (equation_c (on_curve i)))

theorem generator_coords (i : Fin 3) : affineCoords (generator i)=some (marked i) := rfl

instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem good : Good 19 (coefficient:ℚ) (coefficient:ZMod 19) := by
  refine ⟨by simp [Intg],by simp,?_,?_,?_⟩ <;> decide +kernel

def reduced : Fin 3 → Option (ℕ × ℕ) := ![some (11,13),some (6,17),some (3,9)]

theorem reduction (i : Fin 3) : coords (redHom good (generator i))=reduced i := by
  have intX : Intg 19 (marked i).1 := by fin_cases i <;> decide +kernel
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP good (generator i))=_
  unfold generator
  rw [redP_some_int good _ intX]
  change some (((marked i).1 : ZMod 19).val,((marked i).2 : ZMod 19).val)=reduced i
  fin_cases i <;> decide +kernel

theorem donor_outside (n j : ℤ) : generator 2 ≠ n • generator 0+j • generator 1 :=
  outside_marks (by decide) good (reduction 0) (reduction 1) (reduction 2)
    (m := 9) (n := 9) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n j

noncomputable def groupWord (n j : ℤ) : E.Point :=
  generator 2+(n • generator 0+j • generator 1)

theorem word_outside (n j a b : ℤ) :
    groupWord n j ≠ a • generator 0+b • generator 1 := by
  intro h
  apply donor_outside (a-n) (b-j)
  simp only [sub_zsmul]
  calc
    generator 2 = groupWord n j-(n • generator 0+j • generator 1) := by unfold groupWord; abel
    _ = _ := by rw [h]; abel

def wordCoords (w : ℤ × ℤ) : Option Pair :=
  mordellAdd (some (marked 2))
    (mordellAdd (signedCalc (marked 0) w.1) (signedCalc (marked 1) w.2))

theorem calc_group (n j : ℤ) : affineCoords (groupWord n j)=wordCoords (n,j) := by
  unfold groupWord wordCoords
  rw [affineCoords_add,affineCoords_add,generator_coords,affineCoords_zsmul (generator_coords 0),
    affineCoords_zsmul (generator_coords 1)]

def pair (w : ℤ × ℤ) : Option Pair := do
  let p ← wordCoords w
  if p.1=0 then none else some (decode D p)

def admissible (w : ℤ × ℤ) : Bool := ((pair w).map (physical strip)).getD false

def checkedWord (w : ℤ × ℤ) : Bool :=
  match pair w with
  | none => true
  | some p =>
    decide (p.2^3-p.1^3=strip.gap) &&
      (!physical strip p || (singleSecant strip p && !cubeRat (corner strip p)))

theorem checked : words.length=25 ∧ (words.filter admissible).length=3 ∧
    words.all checkedWord=true := by
  decide +kernel

theorem word_certificate {n j : ℤ} (h : n.natAbs+j.natAbs≤3) {p : Pair}
    (hp : pair (n,j)=some p) (he : physical strip p=true) :
    p.2^3-p.1^3=strip.gap ∧ singleSecant strip p=true ∧ cubeRat (corner strip p)=false := by
  have hc := List.all_eq_true.mp checked.2.2 (n,j) ((words_exact n j).mpr h)
  simpa [checkedWord,hp,he,Bool.and_eq_true_iff] using hc

theorem no_completion (n j : ℤ) (h : n.natAbs+j.natAbs≤3) {X Y : ℚ}
    (hp : affineCoords (groupWord n j)=some (X,Y)) (hx : X≠0)
    (he : physical strip (decode D (X,Y))=true) :
    ¬ ∃ r : ℚ, r^3=corner strip (decode D (X,Y)) := by
  have hs : pair (n,j)=some (decode D (X,Y)) := by
    unfold pair
    rw [←calc_group,hp]
    simp [hx]
  rintro ⟨r,hr⟩
  have hcube := cubeRat_of_cube r
  rw [hr,(word_certificate h hs he).2.2] at hcube
  contradiction

theorem witness_controls {n j : ℤ} (h : n.natAbs+j.natAbs≤3) {p : Pair}
    (hp : pair (n,j)=some p) (he : physical strip p=true) :
    ((∀ i, ∑ k, values strip p i k = ∑ k, values strip p 0 k) ∧
      (∀ j, ∑ k, values strip p k j = ∑ k, values strip p 0 k)) ∧
    (∀ (r : ℝ), r^3=(corner strip p:ℝ) → ∀ (a : Bool) (i : Fin 3) (j : Fin 4),
      axisDet strip p a i j r=0 ↔ a=false ∧ i=0 ∧ j=1) := by
  have w := word_certificate h hp he
  exact ⟨six_sums strip p strip_checked.2.2.2.2.2.1 strip_checked.2.2.2.2.2.2.1 w.1,
    fun _ e => single_secant_sound w.2.1 e⟩

def control : Pair := (688272/67,705276/67)

theorem control_verified :
    pair (-1,0)=some control ∧ physical strip control=true ∧
    corner strip control=9663670389066596556804480681/1595378921992192 := by
  decide +kernel

end OMA.WitnessSingleSecantCosets

#print axioms OMA.WitnessSingleSecantCosets.strip_checked
#print axioms OMA.WitnessSingleSecantCosets.strip_construction
#print axioms OMA.WitnessSingleSecantCosets.reduction
#print axioms OMA.WitnessSingleSecantCosets.donor_outside
#print axioms OMA.WitnessSingleSecantCosets.word_outside
#print axioms OMA.WitnessSingleSecantCosets.calc_group
#print axioms OMA.WitnessSingleSecantCosets.checked
#print axioms OMA.WitnessSingleSecantCosets.witness_controls
#print axioms OMA.WitnessSingleSecantCosets.no_completion
#print axioms OMA.WitnessSingleSecantCosets.control_verified
