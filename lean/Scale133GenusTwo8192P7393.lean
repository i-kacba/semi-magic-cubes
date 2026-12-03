import Scale133GenusTwo8192P7393Tiles
import Scale133GenusTwo8192P7393Cover
import Scale133GenusTwo8192P7393Cubes
import Scale133GenusTwo8192P7393Rows
import Scale133GenusTwo8192P7393Grid

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem valid7393 : D7393.Valid where
  atlas := ⟨by decide +kernel,by decide +kernel,small7393,large7393,cover7393⟩
  level := by decide +kernel
  model := by decide +kernel
  embedding := by decide +kernel
  zeta := by decide +kernel
  anchors := by decide +kernel
  infinity := by decide +kernel
  cubes := cubes7393
  rows := rows7393
  grid := grid7393

#print axioms valid7393

end OMA.SemiMagicCubes.Scale133Local.High
