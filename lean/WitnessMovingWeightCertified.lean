import WitnessMovingWeightData

/-! Polynomial factor removal and identification with the R56 weight. -/

namespace OMA.WitnessMovingWeight

open OMA.WitnessFixedStepTriples (sumRoots)
open OMA.WitnessRelaxedSteps (endpoint)

def parameters (a b : ℤ) : Point :=
  (matrix.1*a+matrix.2.1*b,matrix.2.2.1*a+matrix.2.2.2*b)

def model (a b : ℤ) : Cloud :=
  let (m,n) := parameters a b
  unscale (true,true) (true,true) m n

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem factor_identity (m n : ℤ) :
    numerator (unscale (true,true) (true,true) m n) =
      homogeneous residual m n * (homogeneous removed m n)^3 := by
  norm_num [numerator,unscale,chord,reflect,chart,homogeneous,residual,removed] <;> ring

theorem model_cube {a b : ℤ} (hd : (model a b).den≠0)
    (hp : 0<forced (model a b)) {z : ℚ} (hz : z^3=forced (model a b)) :
    ∃ r : ℤ, homogeneous residual (parameters a b).1 (parameters a b).2 = r^3 :=
  residual_cube hd (factor_identity _ _) hp hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem anchor_data :
    a3=sumRoots (endpoint false).first ∧ b3=sumRoots (endpoint false).last ∧
    secantSlope=(sumRoots (endpoint true).last-b3)/(sumRoots (endpoint true).first-a3) ∧
    tangentSlope=7*a3/b3 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem weight_line (a b : ℤ) :
    let c := chart (parameters a b).1 (parameters a b).2
    (b:ℚ)*((c.u:ℚ)+(c.v:ℚ)-b3*c.den) =
      (secantSlope*b+(tangentSlope-secantSlope)*a)*((c.x:ℚ)+(c.y:ℚ)-a3*c.den) := by
  dsimp only [parameters,matrix,chart]
  push_cast
  norm_num [secantSlope,tangentSlope,a3,b3] <;> ring

theorem old_weight_scope : ∀ t ∈ old, t.den≤96 → t=1/2 ∨ t=1/3 := by
  intro t ht hb
  have h : old.all (fun t => decide (96 < t.den ∨ t=1/2 ∨ t=1/3))=true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp h t ht)).resolve_left (not_lt_of_ge hb)

end OMA.WitnessMovingWeight

#print axioms OMA.WitnessMovingWeight.factor_identity
#print axioms OMA.WitnessMovingWeight.model_cube
#print axioms OMA.WitnessMovingWeight.anchor_data
#print axioms OMA.WitnessMovingWeight.weight_line
#print axioms OMA.WitnessMovingWeight.old_weight_scope
