import WitnessFermatPrimePowerData
import RationalGapDenominator

/-! Split prime-power multipliers for the anchored Fermat four-cycle. -/

namespace OMA.WitnessFermatCycle

open OMA.WitnessFixedSum
open OMA.SemiMagicCubes.RationalGapDenominator (Q Q_not_dvd)

def signedRoot (e f h i : ℕ) : Fin 4 → ℤ := ![(e:ℤ), (i:ℤ), -(h:ℤ), -(f:ℤ)]

def loss : Fin 4 → ℕ := ![0, 491076008655825370141, 699397406670284352000, 909794192912377186141]

def sign (u : Fin 4) : Bool := decide (u.val < 2)

theorem loss_increasing : ∀ u v : Fin 4, u < v → loss u < loss v := by decide +kernel

theorem signed_cubes {k e f h i : ℕ} (hs : Anchored k e f h i) (u : Fin 4) :
    signedRoot e f h i u ^ 3 = (e:ℤ)^3 - (k:ℤ)^3 * (loss u : ℤ) := by
  obtain ⟨-, -, hRow, -, -, hCol, hLast⟩ := hs
  zify at hRow hCol hLast
  fin_cases u
  · simp [signedRoot,loss]
  · simp [signedRoot,loss]
    linear_combination hLast - hRow
  · simp [signedRoot,loss]
    linear_combination -hCol
  · simp [signedRoot,loss]
    linear_combination -hRow

theorem signed_gap {k e f h i : ℕ} (hs : Anchored k e f h i) {u v : Fin 4} (huv : u < v) :
    signedRoot e f h i u ^ 3 - signedRoot e f h i v ^ 3 =
      (k:ℤ)^3 * ((loss v - loss u : ℕ) : ℤ) := by
  rw [signed_cubes hs u, signed_cubes hs v, Int.ofNat_sub (loss_increasing u v huv).le]
  ring

theorem signed_root_sign {k e f h i : ℕ} (hs : Anchored k e f h i) (u : Fin 4) :
    HasSign (sign u) (signedRoot e f h i u) := by
  have he : 0 < e := hs.2.1 e (by simp)
  have hf : 0 < f := hs.2.1 f (by simp)
  have hh : 0 < h := hs.2.1 h (by simp)
  have hi : 0 < i := hs.2.1 i (by simp)
  fin_cases u <;> simp [HasSign, sign, signedRoot] <;> assumption

set_option maxRecDepth 20000 in
/-- The finite certificates rule out every signed gap with `k≥7`, `k≡1 mod 6`,
whenever `k³` divides the root difference. -/
theorem no_signed_anchor_pair {k e f h i : ℕ} (hs : Anchored k e f h i) (hk : 7 ≤ k) (hm : k%6=1)
    {u v : Fin 4} (huv : u < v) :
    ¬ ((k:ℤ)^3 ∣ signedRoot e f h i u - signedRoot e f h i v) := by
  intro hdiv
  have hgap := signed_gap hs huv
  have hx := signed_root_sign hs u
  have hy := signed_root_sign hs v
  change u.val < v.val at huv
  fin_cases u <;> fin_cases v <;> norm_num at huv
  · exact signed_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor0_ok.2) factor0_ok.1 check0 hk hm hx hy hgap hdiv
  · exact signed_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor1_ok.2) factor1_ok.1 check1 hk hm hx hy hgap hdiv
  · exact signed_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor2_ok.2) factor2_ok.1 check2 hk hm hx hy hgap hdiv
  · exact signed_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor3_ok.2) factor3_ok.1 check3 hk hm hx hy hgap hdiv
  · exact signed_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor4_ok.2) factor4_ok.1 check4 hk hm hx hy hgap hdiv
  · exact signed_gap_excluded (by decide) (by decide)
      (chain_primes anchorPrimeChain_ok factor5_ok.2) factor5_ok.1 check5 hk hm hx hy hgap hdiv

/-- Equal residues for a unit pair at `p≠3` lift to the full cubed prime power
when their cubes are congruent there. -/
theorem lift_equal_phase {p j : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {X Y : ℤ} (hXu : ¬ (p:ℤ) ∣ X)
    (hPhase : (p:ℤ) ∣ X-Y) (hCube : ((p:ℤ)^j)^3 ∣ X^3-Y^3) :
    ((p:ℤ)^j)^3 ∣ X-Y := by
  have hNorm : ¬ (p:ℤ) ∣ Q X Y := Q_not_dvd hp hp3 hXu hPhase
  have hCop : IsCoprime (((p:ℤ)^j)^3) (Q X Y) :=
    (((Nat.prime_iff_prime_int.mp hp).irreducible.isCoprime_or_dvd (Q X Y)).resolve_right hNorm).pow_left.pow_left
  have he : X^3-Y^3 = (X-Y)*Q X Y := by unfold Q; ring
  apply hCop.dvd_of_dvd_mul_right
  rwa [← he]

/-- Local phase pigeonhole for the four unmarked roots, with primitivity at `p`. -/
theorem local_signed_pair {p j e f h i : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hj : 0 < j)
    (hs : Anchored (p^j) e f h i) (hprim : ¬ (p∣e ∧ p∣f ∧ p∣h ∧ p∣i)) :
    ∃ u v : Fin 4, u < v ∧ ((p:ℤ)^j)^3 ∣ signedRoot e f h i u - signedRoot e f h i v := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : ((p:ℕ):ZMod p) = 0 := ZMod.natCast_self p
  have hRed (u : Fin 4) : ((signedRoot e f h i u : ℤ):ZMod p)^3 = (e:ZMod p)^3 := by
    have h := congrArg (fun z : ℤ => (z:ZMod p)) (signed_cubes hs u)
    push_cast at h
    simpa [hp0, hj.ne'] using h
  have hUnit (u : Fin 4) : ¬ (p:ℤ) ∣ signedRoot e f h i u := by
    intro hdiv
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
    have he0 : (e:ZMod p)^3=0 := by rw [← hRed u,h0]; simp
    have allzero (v : Fin 4) : ((signedRoot e f h i v : ℤ):ZMod p) = 0 := by
      have h := hRed v
      rw [he0] at h
      simpa using h
    apply hprim
    refine ⟨(ZMod.natCast_eq_zero_iff e p).mp ?_, (ZMod.natCast_eq_zero_iff f p).mp ?_,
      (ZMod.natCast_eq_zero_iff h p).mp ?_, (ZMod.natCast_eq_zero_iff i p).mp ?_⟩
    · simpa [signedRoot] using allzero 0
    · simpa [signedRoot] using allzero 3
    · simpa [signedRoot] using allzero 2
    · simpa [signedRoot] using allzero 1
  have hSame : ∃ u v : Fin 4, u < v ∧
      ((signedRoot e f h i u : ℤ):ZMod p) = ((signedRoot e f h i v : ℤ):ZMod p) := by
    let X (u : Fin 4) := ((signedRoot e f h i u : ℤ):ZMod p)
    have eq (u : Fin 4) : X u ^ 3 = X 0 ^ 3 := (hRed u).trans (hRed 0).symm
    rcases four_same_cube (X 0) (X 1) (X 2) (X 3) (eq 1) (eq 2) (eq 3) with e0 | e1 | e2 | e3 | e4 | e5
    · exact ⟨0,1,by decide,e0⟩
    · exact ⟨0,2,by decide,e1⟩
    · exact ⟨0,3,by decide,e2⟩
    · exact ⟨1,2,by decide,e3⟩
    · exact ⟨1,3,by decide,e4⟩
    · exact ⟨2,3,by decide,e5⟩
  obtain ⟨u,v,huv,hEqual⟩ := hSame
  refine ⟨u,v,huv,lift_equal_phase hp hp3 (hUnit u) ?_ ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact sub_eq_zero.mpr hEqual
  · rw [signed_gap hs huv]
    push_cast
    exact dvd_mul_right _ _

/-- All split prime powers, with no bound on `p` or its exponent. -/
theorem anchored_split_prime_power {p j e f h i : ℕ} (hp : p.Prime) (hsplit : p%3=1) (hj : 0 < j)
    (hmin : leastScale (p^j) e f h i = p^j * anchorScale) : ¬ Anchored (p^j) e f h i := by
  intro hs
  have hp3 : p ≠ 3 := by omega
  have hodd : p%2=1 := by
    by_contra! h
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have hp2 := hp.two_le
  have hp7 : 7 ≤ p := by omega
  have hp6 : p%6=1 := by omega
  have hk : 0 < p^j := pow_pos hp.pos _
  have hk7 : 7 ≤ p^j := hp7.trans (Nat.le_of_dvd hk (dvd_pow_self p hj.ne'))
  have hk6 : p^j%6=1 := by rw [Nat.pow_mod,hp6,one_pow]; decide
  have hprim := leastScale_primitive hk hmin p hp (dvd_pow_self p hj.ne')
  obtain ⟨u,v,huv,hpair⟩ := local_signed_pair hp hp3 hj hs hprim
  exact no_signed_anchor_pair hs hk7 hk6 huv (by simpa using hpair)

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.loss_increasing
#print axioms OMA.WitnessFermatCycle.signed_cubes
#print axioms OMA.WitnessFermatCycle.signed_gap
#print axioms OMA.WitnessFermatCycle.signed_root_sign
#print axioms OMA.WitnessFermatCycle.no_signed_anchor_pair
#print axioms OMA.WitnessFermatCycle.lift_equal_phase
#print axioms OMA.WitnessFermatCycle.local_signed_pair
#print axioms OMA.WitnessFermatCycle.anchored_split_prime_power
