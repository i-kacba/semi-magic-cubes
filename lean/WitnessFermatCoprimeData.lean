import WitnessFermatCoprimeArithmetic

/-! Certificates for the remaining scale residues. -/

namespace OMA.WitnessFermatCycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coprimeCheck0 : checkCoprimeGap 491076008655825370141 12523803 factor0 true true = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coprimeCheck1 : checkCoprimeGap 699397406670284352000 14090551 factor1 true false = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coprimeCheck2 : checkCoprimeGap 909794192912377186141 15381583 factor2 true false = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coprimeCheck3 : checkCoprimeGap 208321398014458981859 9410180 factor3 true false = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coprimeCheck4 : checkCoprimeGap 418718184256551816000 11875737 factor4 true false = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coprimeCheck5 : checkCoprimeGap 210396786242092834141 9441326 factor5 false false = true := by decide +kernel

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.coprimeCheck0
#print axioms OMA.WitnessFermatCycle.coprimeCheck1
#print axioms OMA.WitnessFermatCycle.coprimeCheck2
#print axioms OMA.WitnessFermatCycle.coprimeCheck3
#print axioms OMA.WitnessFermatCycle.coprimeCheck4
#print axioms OMA.WitnessFermatCycle.coprimeCheck5
