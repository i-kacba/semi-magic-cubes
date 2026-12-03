import WitnessCrossAttachmentsScope

namespace OMA.WitnessCrossAttachments

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1933_checked : Certificate p193Control 3 [1,1,24,24,10,10] := by
  decide +kernel

end OMA.WitnessCrossAttachments

#print axioms OMA.WitnessCrossAttachments.p1933_checked
