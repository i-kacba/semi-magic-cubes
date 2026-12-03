import WitnessFermatThreeData

/-! Fermat four-cycle exclusions with a factor of three in the denominator multiplier. -/

namespace OMA.WitnessFermatCycle

open OMA.WitnessFixedSum
open OMA.SemiMagicCubes.RationalGapDenominator
  (Q Q_three Q_not_dvd root_congr root_congr_three isCoprime_of_primes)

theorem signed_cubes_mod {p k e f h i : ℕ} (hs : Anchored k e f h i)
    (hpk : p ∣ k) (u : Fin 4) :
    ((signedRoot e f h i u : ℤ) : ZMod p)^3 = (e : ZMod p)^3 := by
  have hk0 := (ZMod.natCast_eq_zero_iff k p).mpr hpk
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (signed_cubes hs u)
  push_cast at h
  simpa [hk0] using h

theorem signed_cube_dvd {p k e f h i : ℕ} (hs : Anchored k e f h i)
    (hpk : p ∣ k) (u v : Fin 4) :
    (p:ℤ) ∣ signedRoot e f h i u ^ 3 - signedRoot e f h i v ^ 3 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [signed_cubes_mod hs hpk u, signed_cubes_mod hs hpk v, sub_self]

theorem signed_unit_least {p k e f h i : ℕ} (hk : 0 < k) (hp : p.Prime) (hpk : p ∣ k)
    (hs : Anchored k e f h i) (hmin : leastScale k e f h i = k*anchorScale) (u : Fin 4) :
    ¬ (p:ℤ) ∣ signedRoot e f h i u := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdiv
  have hu0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
  have he0 : (e:ZMod p)^3=0 := by rw [← signed_cubes_mod hs hpk u, hu0]; simp
  have allzero (v : Fin 4) : ((signedRoot e f h i v : ℤ) : ZMod p) = 0 := by
    have h := signed_cubes_mod hs hpk v
    rw [he0] at h
    simpa using h
  apply leastScale_primitive hk hmin p hp hpk
  refine ⟨(ZMod.natCast_eq_zero_iff e p).mp ?_, (ZMod.natCast_eq_zero_iff f p).mp ?_,
    (ZMod.natCast_eq_zero_iff h p).mp ?_, (ZMod.natCast_eq_zero_iff i p).mp ?_⟩
  · simpa [signedRoot] using allzero 0
  · simpa [signedRoot] using allzero 3
  · simpa [signedRoot] using allzero 2
  · simpa [signedRoot] using allzero 1

theorem signed_equal_phase {p k e f h i : ℕ} (hp : p.Prime) (hpk : p ∣ k)
    (hs : Anchored k e f h i) :
    ∃ u v : Fin 4, u < v ∧ (p:ℤ) ∣ signedRoot e f h i u - signedRoot e f h i v := by
  have : Fact p.Prime := ⟨hp⟩
  let X (u : Fin 4) := ((signedRoot e f h i u : ℤ) : ZMod p)
  have eq (u : Fin 4) : X u ^ 3 = X 0 ^ 3 :=
    (signed_cubes_mod hs hpk u).trans (signed_cubes_mod hs hpk 0).symm
  have divides (u v : Fin 4) (hEqual : X u = X v) :
      (p:ℤ) ∣ signedRoot e f h i u - signedRoot e f h i v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact sub_eq_zero.mpr hEqual
  rcases four_same_cube (X 0) (X 1) (X 2) (X 3) (eq 1) (eq 2) (eq 3) with e0 | e1 | e2 | e3 | e4 | e5
  · exact ⟨0,1,by decide,divides 0 1 e0⟩
  · exact ⟨0,2,by decide,divides 0 2 e1⟩
  · exact ⟨0,3,by decide,divides 0 3 e2⟩
  · exact ⟨1,2,by decide,divides 1 2 e3⟩
  · exact ⟨1,3,by decide,divides 1 3 e4⟩
  · exact ⟨2,3,by decide,divides 2 3 e5⟩

/-- For a pair with equal roots modulo every non-three prime of the multiplier,
the quadratic cofactor consumes exactly one factor of three. -/
theorem three_pair_divisibility {t e f h i : ℕ} (ht : 0 < t)
    (hs : Anchored (3*t) e f h i) (hmin : leastScale (3*t) e f h i = (3*t)*anchorScale)
    {u v : Fin 4} (huv : u < v)
    (hPhase : ∀ p : ℕ, p.Prime → p ∣ 3*t → p ≠ 3 →
      (p:ℤ) ∣ signedRoot e f h i u - signedRoot e f h i v) :
    ∃ q : ℤ, Q (signedRoot e f h i u) (signedRoot e f h i v) = 3*q ∧
      9*(t:ℤ)^3 ∣ signedRoot e f h i u - signedRoot e f h i v := by
  let X := signedRoot e f h i u
  let Y := signedRoot e f h i v
  have unit (p : ℕ) (hp : p.Prime) (hpk : p ∣ 3*t) : ¬ (p:ℤ) ∣ X :=
    signed_unit_least (by positivity) hp hpk hs hmin u
  have h3 : 3 ∣ 3*t := dvd_mul_right _ _
  obtain ⟨q,hQ,hq⟩ := Q_three (unit 3 Nat.prime_three h3) (root_congr_three (signed_cube_dvd hs h3 u v))
  have hCoprime : IsCoprime (9*(t:ℤ)^3) q := by
    apply isCoprime_of_primes
    intro p hp hd
    have hpz := Nat.prime_iff_prime_int.mp hp
    have hk3 : 9*(t:ℤ)^3 ∣ ((3:ℤ)*t)^3 := ⟨3, by ring⟩
    have hpk : p ∣ 3*t := by exact_mod_cast hpz.dvd_of_dvd_pow (hd.trans hk3)
    rcases eq_or_ne p 3 with rfl | hp3
    · exact hq
    · intro hdq
      apply Q_not_dvd hp hp3 (unit p hp hpk) (hPhase p hp hpk hp3)
      rw [hQ]
      exact hdq.mul_left _
  have hG := signed_gap hs huv
  push_cast at hG
  have e : X^3-Y^3 = (X-Y)*Q X Y := by unfold Q; ring
  rw [hQ] at e
  have eq : (X-Y)*q = 9*(t:ℤ)^3*((loss v-loss u : ℕ):ℤ) := by
    have z : 3*((X-Y)*q - 9*(t:ℤ)^3*((loss v-loss u : ℕ):ℤ))=0 := by
      change X^3-Y^3 = (3*(t:ℤ))^3*((loss v-loss u : ℕ):ℤ) at hG
      linear_combination hG-e
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by decide))
  refine ⟨q,hQ,hCoprime.dvd_of_dvd_mul_right ?_⟩
  rw [eq]
  exact dvd_mul_right _ _

set_option maxRecDepth 20000 in
theorem no_three_anchor_pair {t e f h i : ℕ} (ht : 0 < t) (hs : Anchored (3*t) e f h i)
    (hmin : leastScale (3*t) e f h i = (3*t)*anchorScale)
    {u v : Fin 4} (huv : u < v)
    (hPhase : ∀ p : ℕ, p.Prime → p ∣ 3*t → p ≠ 3 →
      (p:ℤ) ∣ signedRoot e f h i u - signedRoot e f h i v) : False := by
  obtain ⟨q,hQ,hdiv⟩ := three_pair_divisibility ht hs hmin huv hPhase
  have hY := signed_unit_least (by positivity) Nat.prime_three (dvd_mul_right 3 t) hs hmin v
  have hgap := signed_gap hs huv
  push_cast at hgap
  have hx := signed_root_sign hs u
  have hy := signed_root_sign hs v
  change u.val < v.val at huv
  fin_cases u <;> fin_cases v <;> norm_num at huv
  · exact three_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor0_ok.2) factor0_ok.1 threeCheck0 ht hx hy hY hQ hgap hdiv
  · exact three_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor1_ok.2) factor1_ok.1 threeCheck1 ht hx hy hY hQ hgap hdiv
  · exact three_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor2_ok.2) factor2_ok.1 threeCheck2 ht hx hy hY hQ hgap hdiv
  · exact three_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor3_ok.2) factor3_ok.1 threeCheck3 ht hx hy hY hQ hgap hdiv
  · exact three_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor4_ok.2) factor4_ok.1 threeCheck4 ht hx hy hY hQ hgap hdiv
  · exact three_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor5_ok.2) factor5_ok.1 threeCheck5 ht hx hy hY hQ hgap hdiv

/-- A factor of three, any inert support, and at most one distinct split prime. -/
theorem anchored_three_mixed {P t e f h i : ℕ} (ht : 0 < t)
    (hSupport : ∀ p : ℕ, p.Prime → p ∣ 3*t → p=3 ∨ p%3=2 ∨ p=P)
    (hmin : leastScale (3*t) e f h i = (3*t)*anchorScale) : ¬ Anchored (3*t) e f h i := by
  intro hs
  have phase : ∃ u v : Fin 4, u < v ∧ (P.Prime ∧ P ∣ 3*t →
      (P:ℤ) ∣ signedRoot e f h i u - signedRoot e f h i v) := by
    by_cases hP : P.Prime ∧ P ∣ 3*t
    · obtain ⟨u,v,huv,hdiv⟩ := signed_equal_phase hP.1 hP.2 hs
      exact ⟨u,v,huv,fun _ => hdiv⟩
    · exact ⟨0,1,by decide,fun h => (hP h).elim⟩
  obtain ⟨u,v,huv,hPh⟩ := phase
  apply no_three_anchor_pair ht hs hmin huv
  intro p hp hpk hp3
  rcases hSupport p hp hpk with hthree | hinert | rfl
  · exact (hp3 hthree).elim
  · exact root_congr hp hinert (signed_unit_least (by positivity) hp hpk hs hmin v) (signed_cube_dvd hs hpk u v)
  · exact hPh ⟨hp,hpk⟩

theorem anchored_power_three {j e f h i : ℕ} (hj : 0 < j)
    (hmin : leastScale (3^j) e f h i = 3^j*anchorScale) : ¬ Anchored (3^j) e f h i := by
  obtain ⟨t,ht⟩ : 3 ∣ (3:ℕ)^j := dvd_pow_self 3 hj.ne'
  have htpos : 0 < t := by
    have hk : 0 < (3:ℕ)^j := by positivity
    omega
  rw [ht] at hmin ⊢
  refine anchored_three_mixed (P := 3) htpos ?_ hmin
  intro p hp hpk
  rw [← ht] at hpk
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hpk))

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.signed_cubes_mod
#print axioms OMA.WitnessFermatCycle.signed_cube_dvd
#print axioms OMA.WitnessFermatCycle.signed_unit_least
#print axioms OMA.WitnessFermatCycle.signed_equal_phase
#print axioms OMA.WitnessFermatCycle.three_pair_divisibility
#print axioms OMA.WitnessFermatCycle.no_three_anchor_pair
#print axioms OMA.WitnessFermatCycle.anchored_three_mixed
#print axioms OMA.WitnessFermatCycle.anchored_power_three
