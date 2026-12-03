import TwistedCubicIdeal103Trace09

namespace OMA.SemiMagicCubes.TwistedCubicIdeal103
open TwistedCubicProp3

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem factorStep0 (x1 x2 x3 y1 y2 y3 : ℝ)  : (1)*((x1-(x3))^2+(y1-(y3))^2)=(x1^2 - 2*x1*x3 + x3^2 + y1^2 - 2*y1*y3 + y3^2) := by
  ring

end OMA.SemiMagicCubes.TwistedCubicIdeal103
