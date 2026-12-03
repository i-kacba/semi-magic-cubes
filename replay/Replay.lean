import FirstAxialGap
import WholeSquareDistinctValueCounts
import WholeSquareHeronTwoLineHeight
import WholeSquareOffJJets
import WholeSquareOffJRank
import WholeSquareOuterSlopeSharpGrid
import Lean.Util.CollectAxioms

/-! Representative results and finite certificates, with a transitive axiom check. -/

open Lean Elab Command

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in #[
      ``OMA.SemiMagicCubes.semiMagic_iff_additive,
      ``OMA.SemiMagicCubes.semiMagic_iff_translated,
      ``OMA.SemiMagicCubes.ResearchClaims.eightCube_certificate,
      ``OMA.SemiMagicCubes.ResearchClaims.eightCube_missing_cell,
      ``OMA.SemiMagicCubes.FirstAxialGap.axial_gaps_gt_3367,
      ``OMA.SemiMagicCubes.WholeSquareDistinctValueCounts.seven_forces_nine,
      ``OMA.SemiMagicCubes.OffJ.macaulay_rank_35,
      ``OMA.SemiMagicCubes.OffJ.residual_coefficients,
      ``OMA.SemiMagicCubes.WholeSquareOuterSlopeSharpGrid.whole_grid_lcm,
      ``OMA.SemiMagicCubes.WholeSquareOuterSlopeSharpGrid.whole_grid_product,
      ``OMA.SemiMagicCubes.WholeSquareHeronTwoLineHeight.projective_pair_height] do
    let axioms ← collectAxioms theoremName
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "{theoremName} depends on unexpected axioms: {unexpected}"
