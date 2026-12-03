import WitnessCrossAttachmentsScope

namespace OMA.WitnessCrossAttachments

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fresh1_checked : Certificate freshControl 1 [3,4,32,36,8,10] := by
  decide +kernel

end OMA.WitnessCrossAttachments

#print axioms OMA.WitnessCrossAttachments.fresh1_checked
