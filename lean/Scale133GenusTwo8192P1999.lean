import Scale133GenusTwo8192P1999Tiles
import Scale133GenusTwo8192P1999Cover
import Scale133GenusTwo8192P1999Cubes
import Scale133GenusTwo8192P1999Rows
import Scale133GenusTwo8192P1999Grid

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem valid1999 : D1999.Valid where
  atlas := ⟨by decide +kernel,by decide +kernel,small1999,large1999,cover1999⟩
  level := by decide +kernel
  model := by decide +kernel
  embedding := by decide +kernel
  zeta := by decide +kernel
  anchors := by decide +kernel
  infinity := by decide +kernel
  cubes := cubes1999
  rows := rows1999
  grid := grid1999

#print axioms valid1999

end OMA.SemiMagicCubes.Scale133Local.High
