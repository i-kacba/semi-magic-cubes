import WitnessFermatCoprimeData

/-! Least denominator multipliers prime to three, with at most one split prime. -/

namespace OMA.WitnessFermatCycle

open OMA.WitnessFixedSum
open OMA.SemiMagicCubes.RationalGapDenominator (Q Q_not_dvd root_congr isCoprime_of_primes)

/-- A phase shared at every prime divisor of a multiplier prime to 3
forces divisibility of the signed root gap by the full cube. -/
theorem coprime_pair_divisibility {k e f h i : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (hs : Anchored k e f h i) (hmin : leastScale k e f h i = k*anchorScale)
    {u v : Fin 4} (huv : u < v)
    (hPhase : ∀ p : ℕ, p.Prime → p ∣ k → (p:ℤ) ∣ signedRoot e f h i u - signedRoot e f h i v) :
    (k:ℤ)^3 ∣ signedRoot e f h i u - signedRoot e f h i v := by
  let X := signedRoot e f h i u
  let Y := signedRoot e f h i v
  have hCop : IsCoprime ((k:ℤ)^3) (Q X Y) := by
    apply isCoprime_of_primes
    intro p hp hpCube
    have hpk : p ∣ k := by exact_mod_cast (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpCube
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hpk)
    exact Q_not_dvd hp hp3 (signed_unit_least hk hp hpk hs hmin u) (hPhase p hp hpk)
  have e : X^3-Y^3 = (X-Y)*Q X Y := by unfold Q; ring
  apply hCop.dvd_of_dvd_mul_right
  rw [← e, signed_gap hs huv]
  exact dvd_mul_right _ _

set_option maxRecDepth 20000 in
theorem no_coprime_anchor_pair {k e f h i : ℕ} (hs : Anchored k e f h i)
    (hk : 7 ≤ k) (h3 : k%3 ≠ 0) {u v : Fin 4} (huv : u < v) :
    ¬ ((k:ℤ)^3 ∣ signedRoot e f h i u - signedRoot e f h i v) := by
  by_cases h6 : k%6=1
  · exact no_signed_anchor_pair hs hk h6 huv
  intro hdiv
  have hgap := signed_gap hs huv
  have hx := signed_root_sign hs u
  have hy := signed_root_sign hs v
  change u.val < v.val at huv
  fin_cases u <;> fin_cases v <;> norm_num at huv
  · exact coprime_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor0_ok.2) factor0_ok.1 coprimeCheck0 hk h3 h6 hx hy hgap hdiv
  · exact coprime_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor1_ok.2) factor1_ok.1 coprimeCheck1 hk h3 h6 hx hy hgap hdiv
  · exact coprime_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor2_ok.2) factor2_ok.1 coprimeCheck2 hk h3 h6 hx hy hgap hdiv
  · exact coprime_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor3_ok.2) factor3_ok.1 coprimeCheck3 hk h3 h6 hx hy hgap hdiv
  · exact coprime_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor4_ok.2) factor4_ok.1 coprimeCheck4 hk h3 h6 hx hy hgap hdiv
  · exact coprime_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor5_ok.2) factor5_ok.1 coprimeCheck5 hk h3 h6 hx hy hgap hdiv

theorem anchored_coprime_mixed {P k e f h i : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (hSupport : ∀ p : ℕ, p.Prime → p ∣ k → p%3=2 ∨ p=P)
    (hmin : leastScale k e f h i = k*anchorScale) : ¬ Anchored k e f h i := by
  by_cases hinert : InertSupport k
  · exact anchored_inert_least hk hinert hmin
  intro hs
  unfold InertSupport at hinert
  push Not at hinert
  obtain ⟨p,hp,hpk,hp2⟩ := hinert
  have ep : p = P := (hSupport p hp hpk).resolve_left hp2
  have hp3 : p ≠ 3 := fun e => h3 (e ▸ hpk)
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    by_contra! h
    interval_cases p <;> first | omega | norm_num at hp
  have hk7 : 7 ≤ k := hp7.trans (Nat.le_of_dvd hk hpk)
  obtain ⟨u,v,huv,phase⟩ := signed_equal_phase hp hpk hs
  apply no_coprime_anchor_pair hs hk7 (fun e => h3 (Nat.dvd_of_mod_eq_zero e)) huv
  apply coprime_pair_divisibility hk h3 hs hmin huv
  intro q hq hqk
  rcases hSupport q hq hqk with hq2 | eq
  · exact root_congr hq hq2 (signed_unit_least hk hq hqk hs hmin v) (signed_cube_dvd hs hqk u v)
  · rwa [eq, ← ep]

/-- Combined split-support exclusion, including every power of three and every inert factor. -/
theorem anchored_at_most_one_split {P k e f h i : ℕ} (hk : 0 < k)
    (hSupport : ∀ p : ℕ, p.Prime → p ∣ k → p=3 ∨ p%3=2 ∨ p=P)
    (hmin : leastScale k e f h i = k*anchorScale) : ¬ Anchored k e f h i := by
  by_cases h3 : 3 ∣ k
  · obtain ⟨t,rfl⟩ := h3
    exact anchored_three_mixed (show 0 < t by omega) hSupport hmin
  · exact anchored_coprime_mixed hk h3 (fun p hp hpk =>
      (hSupport p hp hpk).resolve_left (fun e => h3 (e ▸ hpk))) hmin

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.coprime_pair_divisibility
#print axioms OMA.WitnessFermatCycle.no_coprime_anchor_pair
#print axioms OMA.WitnessFermatCycle.anchored_coprime_mixed
#print axioms OMA.WitnessFermatCycle.anchored_at_most_one_split
