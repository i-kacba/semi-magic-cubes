import WitnessCommonSumJoin

/-! Separating primes for the R25 input manifest. -/

namespace OMA.WitnessCommonSumJoin

open OMA.WitnessFixedSum (prattChain prattChain_prime)

def primes : List ℕ := [20011, 20071, 20089, 20101, 20107, 20113, 20143, 20149, 20161, 20173, 20233, 20323, 20347, 20353, 20359, 20407]

def characterPrimeChain : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(3, 2, [(2, 1)]),
    (5, 2, [(2, 2)]),
    (11, 2, [(2, 1), (5, 1)]),
    (23, 5, [(2, 1), (11, 1)]),
    (7, 3, [(2, 1), (3, 1)]),
    (29, 2, [(2, 2), (7, 1)]),
    (20011, 12, [(2, 1), (3, 1), (5, 1), (23, 1), (29, 1)]),
    (37, 2, [(2, 2), (3, 2)]),
    (223, 3, [(2, 1), (3, 1), (37, 1)]),
    (20071, 3, [(2, 1), (3, 2), (5, 1), (223, 1)]),
    (31, 3, [(2, 1), (3, 1), (5, 1)]),
    (20089, 7, [(2, 3), (3, 4), (31, 1)]),
    (67, 2, [(2, 1), (3, 1), (11, 1)]),
    (20101, 6, [(2, 2), (3, 1), (5, 2), (67, 1)]),
    (1117, 2, [(2, 2), (3, 2), (31, 1)]),
    (20107, 2, [(2, 1), (3, 2), (1117, 1)]),
    (19, 2, [(2, 1), (3, 2)]),
    (419, 2, [(2, 1), (11, 1), (19, 1)]),
    (20113, 10, [(2, 4), (3, 1), (419, 1)]),
    (373, 2, [(2, 2), (3, 1), (31, 1)]),
    (20143, 5, [(2, 1), (3, 3), (373, 1)]),
    (73, 5, [(2, 3), (3, 2)]),
    (20149, 2, [(2, 2), (3, 1), (23, 1), (73, 1)]),
    (20161, 13, [(2, 6), (3, 2), (5, 1), (7, 1)]),
    (41, 6, [(2, 3), (5, 1)]),
    (20173, 2, [(2, 2), (3, 1), (41, 2)]),
    (281, 3, [(2, 3), (5, 1), (7, 1)]),
    (20233, 5, [(2, 3), (3, 2), (281, 1)]),
    (47, 5, [(2, 1), (23, 1)]),
    (1129, 11, [(2, 3), (3, 1), (47, 1)]),
    (20323, 2, [(2, 1), (3, 2), (1129, 1)]),
    (113, 3, [(2, 4), (7, 1)]),
    (3391, 3, [(2, 1), (3, 1), (5, 1), (113, 1)]),
    (20347, 3, [(2, 1), (3, 1), (3391, 1)]),
    (13, 2, [(2, 2), (3, 1)]),
    (53, 2, [(2, 2), (13, 1)]),
    (20353, 5, [(2, 7), (3, 1), (53, 1)]),
    (20359, 11, [(2, 1), (3, 3), (13, 1), (29, 1)]),
    (89, 3, [(2, 3), (11, 1)]),
    (179, 2, [(2, 1), (89, 1)]),
    (20407, 5, [(2, 1), (3, 1), (19, 1), (179, 1)])]

theorem characterPrimeChain_ok : prattChain [2] characterPrimeChain = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem primes_valid : ∀ p ∈ primes, primeOK p := by
  have h : primes.all (fun p => decide (p%3=1 ∧ p<65536) &&
    characterPrimeChain.any (fun c => c.1 == p)) = true := by decide +kernel
  intro p hp
  have h0 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
  obtain ⟨c,hc,he⟩ := h0.2
  have hprime := prattChain_prime (known := [2]) (by simp [Nat.prime_two]) characterPrimeChain_ok c hc
  exact ⟨he ▸ hprime,h0.1.1,h0.1.2⟩

end OMA.WitnessCommonSumJoin

#print axioms OMA.WitnessCommonSumJoin.characterPrimeChain_ok
#print axioms OMA.WitnessCommonSumJoin.primes_valid
