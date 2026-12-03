import WitnessCrossAttachmentsScope

namespace OMA.WitnessCrossAttachments

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r122_checked : Certificate r12Control 2 [2,1,28,24,12,10] := by
  decide +kernel

end OMA.WitnessCrossAttachments

#print axioms OMA.WitnessCrossAttachments.r122_checked
