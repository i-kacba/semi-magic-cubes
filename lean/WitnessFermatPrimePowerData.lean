import WitnessFermatPrimePowerArithmetic

namespace OMA.WitnessFermatCycle
open OMA.WitnessFixedSum

/-! Exact divisor certificates for the six signed gaps. -/

def anchorPrimeChain : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(3, 2, [(2, 1)]),
    (5, 2, [(2, 2)]),
    (7, 3, [(2, 1), (3, 1)]),
    (13, 2, [(2, 2), (3, 1)]),
    (19, 2, [(2, 1), (3, 2)]),
    (29, 2, [(2, 2), (7, 1)]),
    (31, 3, [(2, 1), (3, 1), (5, 1)]),
    (37, 2, [(2, 2), (3, 2)]),
    (43, 3, [(2, 1), (3, 1), (7, 1)]),
    (61, 2, [(2, 2), (3, 1), (5, 1)]),
    (79, 3, [(2, 1), (3, 1), (13, 1)]),
    (97, 5, [(2, 5), (3, 1)]),
    (109, 6, [(2, 2), (3, 3)]),
    (127, 3, [(2, 1), (3, 2), (7, 1)]),
    (151, 6, [(2, 1), (3, 1), (5, 2)]),
    (163, 2, [(2, 1), (3, 4)]),
    (223, 3, [(2, 1), (3, 1), (37, 1)]),
    (421, 2, [(2, 2), (3, 1), (5, 1), (7, 1)]),
    (11, 2, [(2, 1), (5, 1)]),
    (463, 3, [(2, 1), (3, 1), (7, 1), (11, 1)]),
    (17, 3, [(2, 4)]),
    (1021, 10, [(2, 2), (3, 1), (5, 1), (17, 1)]),
    (23, 5, [(2, 1), (11, 1)]),
    (1381, 2, [(2, 2), (3, 1), (5, 1), (23, 1)]),
    (1459, 3, [(2, 1), (3, 6)]),
    (2521, 17, [(2, 3), (3, 2), (5, 1), (7, 1)]),
    (113, 3, [(2, 4), (7, 1)]),
    (3391, 3, [(2, 1), (3, 1), (5, 1), (113, 1)]),
    (461, 2, [(2, 2), (5, 1), (23, 1)]),
    (13831, 6, [(2, 1), (3, 1), (5, 1), (461, 1)]),
    (173, 2, [(2, 2), (43, 1)]),
    (25951, 3, [(2, 1), (3, 1), (5, 2), (173, 1)]),
    (71, 7, [(2, 1), (5, 1), (7, 1)]),
    (38767, 5, [(2, 1), (3, 1), (7, 1), (13, 1), (71, 1)]),
    (349, 2, [(2, 2), (3, 1), (29, 1)]),
    (73291, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (349, 1)]),
    (89, 3, [(2, 3), (11, 1)]),
    (179, 2, [(2, 1), (89, 1)]),
    (359, 7, [(2, 1), (179, 1)]),
    (10771, 3, [(2, 1), (3, 1), (5, 1), (359, 1)]),
    (323131, 2, [(2, 1), (3, 1), (5, 1), (10771, 1)]),
    (620311, 6, [(2, 1), (3, 1), (5, 1), (23, 1), (29, 1), (31, 1)]),
    (331, 3, [(2, 1), (3, 1), (5, 1), (11, 1)]),
    (13241, 3, [(2, 3), (5, 1), (331, 1)]),
    (1588921, 7, [(2, 3), (3, 1), (5, 1), (13241, 1)])]

theorem anchorPrimeChain_ok : prattChain [2] anchorPrimeChain = true := by decide +kernel

def factor0 : List (ℕ × ℕ) := [(7, 1), (13, 1), (61, 1), (97, 1), (223, 1), (1021, 1), (2521, 1), (1588921, 1)]
theorem factor0_ok : prodPow factor0 = 491076008655825370141 ∧
    factor0.all (fun t => t.1 == 2 || anchorPrimeChain.any (fun c => c.1 == t.1)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check0 : checkSignedGap 491076008655825370141 12523803 factor0 true true = true := by decide +kernel

def factor1 : List (ℕ × ℕ) := [(2, 9), (3, 3), (5, 3), (19, 4), (1459, 3)]
theorem factor1_ok : prodPow factor1 = 699397406670284352000 ∧
    factor1.all (fun t => t.1 == 2 || anchorPrimeChain.any (fun c => c.1 == t.1)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check1 : checkSignedGap 699397406670284352000 14090551 factor1 true false = true := by decide +kernel

def factor2 : List (ℕ × ℕ) := [(7, 1), (13, 1), (79, 1), (109, 1), (127, 1), (421, 1), (463, 1), (3391, 1), (13831, 1)]
theorem factor2_ok : prodPow factor2 = 909794192912377186141 ∧
    factor2.all (fun t => t.1 == 2 || anchorPrimeChain.any (fun c => c.1 == t.1)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check2 : checkSignedGap 909794192912377186141 15381583 factor2 true false = true := by decide +kernel

def factor3 : List (ℕ × ℕ) := [(29, 1), (1381, 1), (25951, 1), (323131, 1), (620311, 1)]
theorem factor3_ok : prodPow factor3 = 208321398014458981859 ∧
    factor3.all (fun t => t.1 == 2 || anchorPrimeChain.any (fun c => c.1 == t.1)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check3 : checkSignedGap 208321398014458981859 9410180 factor3 true false = true := by decide +kernel

def factor4 : List (ℕ × ℕ) := [(2, 6), (3, 3), (5, 3), (7, 1), (13, 1), (19, 3), (1459, 3)]
theorem factor4_ok : prodPow factor4 = 418718184256551816000 ∧
    factor4.all (fun t => t.1 == 2 || anchorPrimeChain.any (fun c => c.1 == t.1)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check4 : checkSignedGap 418718184256551816000 11875737 factor4 true false = true := by decide +kernel

def factor5 : List (ℕ × ℕ) := [(31, 1), (37, 1), (43, 1), (61, 1), (151, 1), (163, 1), (38767, 1), (73291, 1)]
theorem factor5_ok : prodPow factor5 = 210396786242092834141 ∧
    factor5.all (fun t => t.1 == 2 || anchorPrimeChain.any (fun c => c.1 == t.1)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check5 : checkSignedGap 210396786242092834141 9441326 factor5 false false = true := by decide +kernel

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.check0
#print axioms OMA.WitnessFermatCycle.check1
#print axioms OMA.WitnessFermatCycle.check2
#print axioms OMA.WitnessFermatCycle.check3
#print axioms OMA.WitnessFermatCycle.check4
#print axioms OMA.WitnessFermatCycle.check5