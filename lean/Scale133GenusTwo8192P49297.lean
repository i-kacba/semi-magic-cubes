import Scale133GenusTwo8192P49297Tiles
import Scale133GenusTwo8192P49297Cover
import Scale133GenusTwo8192P49297Cubes
import Scale133GenusTwo8192P49297Rows
import Scale133GenusTwo8192P49297Grid

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem valid49297 : D49297.Valid where
  atlas := ⟨by decide +kernel,by decide +kernel,small49297,large49297,cover49297⟩
  level := by decide +kernel
  model := by decide +kernel
  embedding := by decide +kernel
  zeta := by decide +kernel
  anchors := by decide +kernel
  infinity := by decide +kernel
  cubes := cubes49297
  rows := rows49297
  grid := grid49297

#print axioms valid49297

end OMA.SemiMagicCubes.Scale133Local.High
