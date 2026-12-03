import Scale133GenusTwo8192P4789Tiles
import Scale133GenusTwo8192P4789Cover
import Scale133GenusTwo8192P4789Cubes
import Scale133GenusTwo8192P4789Rows
import Scale133GenusTwo8192P4789Grid

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem valid4789 : D4789.Valid where
  atlas := ⟨by decide +kernel,by decide +kernel,small4789,large4789,cover4789⟩
  level := by decide +kernel
  model := by decide +kernel
  embedding := by decide +kernel
  zeta := by decide +kernel
  anchors := by decide +kernel
  infinity := by decide +kernel
  cubes := cubes4789
  rows := rows4789
  grid := grid4789

#print axioms valid4789

end OMA.SemiMagicCubes.Scale133Local.High
