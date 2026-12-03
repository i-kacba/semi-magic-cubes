import WitnessCrossAttachmentsScope

namespace OMA.WitnessCrossAttachments

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fresh3_checked : Certificate freshControl 3 [2,2,28,28,12,12] := by
  decide +kernel

end OMA.WitnessCrossAttachments

#print axioms OMA.WitnessCrossAttachments.fresh3_checked
