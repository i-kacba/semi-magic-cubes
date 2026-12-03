import WitnessCrossAttachmentsScope

namespace OMA.WitnessCrossAttachments

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r120_checked : Certificate r12Control 0 [1,1,24,24,8,8] := by
  decide +kernel

end OMA.WitnessCrossAttachments

#print axioms OMA.WitnessCrossAttachments.r120_checked
