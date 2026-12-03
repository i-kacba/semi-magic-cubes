import WholeSquareJointLogBudget

/-! The tracked logarithmic profile survives the endpoint-sensitive constraints. -/
namespace OMA.SemiMagicCubes.WholeSquareTransverseNorm

open WholeSquareJointLogBudget
open SixGapSharpness (indexPair)

/-- Weak logarithmic constraints from $n_{ik}<6y_kd_i$ on both axes. -/
def Pointwise (x : Budget) : Prop :=
  (∀ r s : Fin 3,
    (x.v.gap r).n0 ≤ x.roots (indexPair r).2 (indexPair s).2 +
      (x.h.gap s).steps (indexPair r).1) ∧
  (∀ r s : Fin 3,
    (x.h.gap r).n0 ≤ x.roots (indexPair s).2 (indexPair r).2 +
      (x.v.gap s).steps (indexPair r).1)

/-- The product estimates retain all three individual transverse widths
and bound their cube by the seventh power of the transverse gap. -/
def Products (x : Budget) : Prop :=
  (∀ s : Fin 3,
    x.v.n0 ≤ x.roots 1 (indexPair s).2 + 2*x.roots 2 (indexPair s).2 +
      2*(x.h.gap s).steps 0 + (x.h.gap s).steps 1 ∧ 3*x.v.n0 ≤ 7*(x.h.gap s).size) ∧
  (∀ s : Fin 3,
    x.h.n0 ≤ x.roots (indexPair s).2 1 + 2*x.roots (indexPair s).2 2 +
      2*(x.v.gap s).steps 0 + (x.v.gap s).steps 1 ∧ 3*x.h.n0 ≤ 7*(x.v.gap s).size) ∧
  3*(x.v.n0+x.h.n0) ≤ 6*x.z + 13*x.minimum

theorem profile_survives : Pointwise profile ∧ Products profile := by
  unfold Pointwise Products
  decide +kernel

/-- The previously disputed horizontal pair saturates the new pointwise
constraint against the first vertical gap. -/
theorem profile_saturates :
    (profile.h.gap 2).n0 = profile.roots 1 2 + (profile.v.gap 0).steps 1 ∧
      (profile.h.gap 2).n0 = 4/5 := by
  decide +kernel

/-- These endpoint bounds alone leave the tracked joint relaxation above
the target exponent after the tracked inert subtraction. -/
theorem profile_still_exceeds_seven_halves :
    profile.Geometry ∧ profile.Credits ∧ profile.Cofactors ∧
      profile.FitsAfterInert (1/10) ∧ Pointwise profile ∧ Products profile ∧
      7 * profile.z < 2 * (profile.e - 1/10) := by
  obtain ⟨ha, hm, -⟩ := feasible_after_inert
  exact ⟨feasible_geometry, feasible_credits, feasible_cofactors, ha,
    profile_survives.1, profile_survives.2, by linarith only [hm]⟩

#print axioms profile_survives
#print axioms profile_saturates
#print axioms profile_still_exceeds_seven_halves

end OMA.SemiMagicCubes.WholeSquareTransverseNorm
