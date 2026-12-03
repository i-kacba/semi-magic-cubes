import WitnessFermatThreeArithmetic

/-! Signed-gap certificates at multipliers divisible by three. -/

namespace OMA.WitnessFermatCycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem threeCheck0 : checkThreeGap 491076008655825370141 4174601 factor0 true true = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem threeCheck1 : checkThreeGap 699397406670284352000 4696850 factor1 true false = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem threeCheck2 : checkThreeGap 909794192912377186141 5127194 factor2 true false = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem threeCheck3 : checkThreeGap 208321398014458981859 3136726 factor3 true false = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem threeCheck4 : checkThreeGap 418718184256551816000 3958579 factor4 true false = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem threeCheck5 : checkThreeGap 210396786242092834141 3147108 factor5 false false = true := by
  decide +kernel

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.threeCheck0
#print axioms OMA.WitnessFermatCycle.threeCheck1
#print axioms OMA.WitnessFermatCycle.threeCheck2
#print axioms OMA.WitnessFermatCycle.threeCheck3
#print axioms OMA.WitnessFermatCycle.threeCheck4
#print axioms OMA.WitnessFermatCycle.threeCheck5
