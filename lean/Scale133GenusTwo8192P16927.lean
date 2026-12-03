import Scale133GenusTwo8192P16927Tiles
import Scale133GenusTwo8192P16927Cover
import Scale133GenusTwo8192P16927Cubes
import Scale133GenusTwo8192P16927Rows
import Scale133GenusTwo8192P16927Grid

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem valid16927 : D16927.Valid where
  atlas := ⟨by decide +kernel,by decide +kernel,small16927,large16927,cover16927⟩
  level := by decide +kernel
  model := by decide +kernel
  embedding := by decide +kernel
  zeta := by decide +kernel
  anchors := by decide +kernel
  infinity := by decide +kernel
  cubes := cubes16927
  rows := rows16927
  grid := grid16927

#print axioms valid16927

end OMA.SemiMagicCubes.Scale133Local.High
