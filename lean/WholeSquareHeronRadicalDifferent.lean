import WholeSquareHeronOffsetField
import WholeSquareHeronDifferentNorm
import WholeSquareHeronGlobalMenu

/-! Discriminant control from the trace dual of a sextic radical. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRadicalDifferent

open scoped NumberField

/-- A rational number whose sixth power becomes integral after multiplication
by a signed sixth-free integer is itself integral. -/
theorem sixth_free_denominator {d : ℤ} (dn : d ≠ 0)
    (free : ∀ p : ℕ, d.natAbs.factorization p < 6) (q : ℚ)
    (integer : ∃ k : ℤ, (d : ℚ) * q^6 = (k : ℚ)) : ∃ z : ℤ, q = (z : ℚ) := by
  obtain ⟨k, hk⟩ := integer
  have frac : q^6 = Rat.divInt k d := by
    rw [Rat.divInt_eq_div]
    apply (eq_div_iff (Int.cast_ne_zero.mpr dn)).2
    simpa [mul_comm] using hk
  have hdvd := Rat.den_dvd k d
  rw [← frac, Rat.den_pow] at hdvd
  have dvd : q.den ^ 6 ∣ d.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  have hd : q.den = 1 := by
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    have p6 := (pow_dvd_pow_of_dvd pd 6).trans dvd
    have depth := (Nat.factorization_le_iff_dvd (pow_ne_zero 6 hp.ne_zero)
      (Int.natAbs_ne_zero.mpr dn)).2 p6 p
    have minDepth : 6 ≤ d.natAbs.factorization p := by simpa [hp.factorization_pow] using depth
    exact (not_le_of_gt (free p)) minDepth
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp hd).symm⟩

/-- The factor δ/σδ is integral at every prime, including the wild primes. -/
theorem integral_radical_ratio {L : Type*} [Field L] [NumberField L] {δ : L}
    {d : ℤ} (dn : d ≠ 0) (root : δ^6 = (d:L)) (σ : L ≃ₐ[ℚ] L) :
    IsIntegral ℤ (δ / σ δ) := by
  have sn : (σ δ)^6 = (d:L) := by rw [← map_pow, root, map_intCast]
  apply IsIntegral.of_pow (n := 6) (by decide)
  rw [div_pow, root, sn, div_self (Int.cast_ne_zero.mpr dn)]
  exact isIntegral_one

/-- Every trace pairing of 1/δ with an algebraic integer is an integer. -/
theorem integral_trace_quotient {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {δ : L} {d : ℤ} (dn : d ≠ 0) (root : δ^6 = (d:L))
    (free : ∀ p : ℕ, d.natAbs.factorization p < 6) (z : 𝓞 L) :
    ∃ k : ℤ, Algebra.trace ℚ L ((z:L)/δ) = (k:ℚ) := by
  classical
  let q := Algebra.trace ℚ L ((z:L)/δ)
  have integral : IsIntegral ℤ (δ * algebraMap ℚ L q) := by
    dsimp [q]
    rw [trace_eq_sum_automorphisms, Finset.mul_sum]
    apply IsIntegral.sum
    intro σ _
    rw [map_div₀ σ, show δ * (σ (z:L) / σ δ) = (δ / σ δ) * σ (z:L) by ring]
    exact (integral_radical_ratio dn root σ).mul (IsIntegral.map σ z.property)
  have rational : IsIntegral ℤ ((d:ℚ)*q^6) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ L).injective).mp
    simpa only [map_mul, map_pow, map_intCast, mul_pow, root] using integral.pow 6
  apply sixth_free_denominator dn free q
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp rational
  exact ⟨k,hk.symm⟩

/-- Global norm divisibility, with the wild primes included. -/
theorem radical_discriminant {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {δ : L} {d : ℤ} (dn : d ≠ 0) (root : δ^6 = (d:L))
    (free : ∀ p : ℕ, d.natAbs.factorization p < 6) :
    d.natAbs ^ Module.finrank ℚ L ∣ (NumberField.discr L).natAbs ^ 6 := by
  have nz : δ ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at root
    exact (Int.cast_ne_zero.mpr dn) root.symm
  exact WholeSquareHeronDifferentNorm.natAbs_pow_dvd_discr_pow_of_trace nz root
    (integral_trace_quotient dn root free)

open WholeSquareHeronGlobalMenu (Square key raw signedPart)
open WholeSquareHeronSexticMenu (sixthPart)

/-- The prime exponents of the signed part used by the physical model. -/
theorem signed_digit (x : ℤ) (p : ℕ) :
    (signedPart x).natAbs.factorization p = x.natAbs.factorization p % 6 := by
  classical
  have ab : (signedPart x).natAbs = sixthPart x.natAbs := by
    unfold signedPart
    split <;> simp
  rw [ab]
  let S := x.natAbs.factorization.support
  have primes {q : ℕ} (h : q ∈ S) : q.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa only [← Nat.support_factorization] using h)
  unfold sixthPart
  rw [Nat.factorization_prod (fun q h => pow_ne_zero _ (primes h).ne_zero),
    Finsupp.finsetSum_apply]
  by_cases hp : p ∈ S
  · rw [Finset.sum_eq_single p]
    · simp [Nat.Prime.factorization_pow (primes hp)]
    · intro q h nq
      simp [Nat.Prime.factorization_pow (primes h), nq]
    · exact fun h => (h hp).elim
  · have zero := Finsupp.notMem_support_iff.mp hp
    rw [zero, Nat.zero_mod]
    apply Finset.sum_eq_zero
    intro q h
    have ne : q ≠ p := fun e => hp (e ▸ h)
    simp [Nat.Prime.factorization_pow (primes h), ne]

/-- Every primitive physical square satisfies the divisibility in any
Galois number field containing the normalizing sixth root of its key. -/
theorem physical_discriminant {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (g : Square) {δ : L} (root : δ^6 = (key g:L)) :
    (key g).natAbs ^ Module.finrank ℚ L ∣ (NumberField.discr L).natAbs ^ 6 := by
  have dn : key g ≠ 0 := by
    intro zero
    have h := WholeSquareHeronGlobalMenu.signed_extraction (WholeSquareHeronGlobalMenu.raw_ne_zero g)
    change raw g.val = key g * _ at h
    exact WholeSquareHeronGlobalMenu.raw_ne_zero g (by simpa [zero] using h)
  apply radical_discriminant dn root
  intro p
  exact (signed_digit (raw g.val) p) ▸ Nat.mod_lt _ (by decide : 0 < 6)

/-- A bound for the sixth power of the root discriminant gives
the same bound for the signed twist in absolute value. -/
theorem physical_class_cap {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (g : Square) {δ : L} (root : δ^6 = (key g:L)) {N : ℕ}
    (cap : (NumberField.discr L).natAbs ^ 6 ≤ N ^ Module.finrank ℚ L) :
    (key g).natAbs ≤ N := by
  have le := (Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)) 6)
    (physical_discriminant g root)).trans cap
  by_contra! h
  exact (Nat.not_lt_of_ge le) (Nat.pow_lt_pow_left h (Module.finrank_pos.ne'))

/-- Apply the different bound to both primitive generators of the same
cyclic subgroup of sextic classes. -/
noncomputable def ramificationWeight (d : ℤ) := d.natAbs.lcm (signedPart (d^5)).natAbs

theorem weighted_discriminant {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {δ : L} {d : ℤ} (dn : d ≠ 0) (root : δ^6 = (d:L))
    (free : ∀ p : ℕ, d.natAbs.factorization p < 6) :
    ramificationWeight d ^ Module.finrank ℚ L ∣ (NumberField.discr L).natAbs ^ 6 := by
  let t := WholeSquareHeronSexticMenu.liftScale (d^5).natAbs
  have extn := WholeSquareHeronGlobalMenu.signed_extraction (pow_ne_zero 5 dn)
  change d^5 = signedPart (d^5) * (t:ℤ)^6 at extn
  have tn : t ≠ 0 := by
    intro ht
    apply pow_ne_zero 5 dn
    simpa [ht] using extn
  have kn : signedPart (d^5) ≠ 0 := by
    intro hk
    exact pow_ne_zero 5 dn (by simpa [hk] using extn)
  have extL : (d:L)^5 = (signedPart (d^5):L) * (t:L)^6 := by exact_mod_cast extn
  have newRoot : (δ^5/(t:L))^6 = (signedPart (d^5):L) := by
    rw [div_pow, (show (δ^5)^6 = (δ^6)^5 by ring), root]
    exact (div_eq_iff (pow_ne_zero 6 (Nat.cast_ne_zero.mpr tn))).mpr extL
  have nf (p : ℕ) : (signedPart (d^5)).natAbs.factorization p < 6 := by
    rw [signed_digit]
    omega
  unfold ramificationWeight
  rw [← Nat.pow_lcm_pow]
  exact Nat.lcm_dvd (radical_discriminant dn root free) (radical_discriminant kn newRoot nf)

theorem weight_digit {d : ℤ} (dn : d ≠ 0) (p : ℕ)
    (free : d.natAbs.factorization p < 6) :
    (ramificationWeight d).factorization p = 6 - Nat.gcd 6 (d.natAbs.factorization p) := by
  have kn : signedPart (d^5) ≠ 0 := by
    have e := WholeSquareHeronGlobalMenu.signed_extraction (pow_ne_zero 5 dn)
    intro hk
    exact pow_ne_zero 5 dn (by simpa [hk] using e)
  rw [ramificationWeight, Nat.factorization_lcm (Int.natAbs_ne_zero.mpr dn)
    (Int.natAbs_ne_zero.mpr kn), Finsupp.sup_apply, signed_digit, Int.natAbs_pow,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  generalize he : d.natAbs.factorization p = e at free ⊢
  interval_cases e <;> decide

/-- Field caps give finiteness of the labelled primitive squares, with the
fixed-twist packet finiteness stated as the remaining geometric premise. -/
theorem finite_of_field_caps (L : Square → Type*) [∀ g, Field (L g)]
    [∀ g, NumberField (L g)] [∀ g, IsGalois ℚ (L g)] (δ : ∀ g, L g)
    (roots : ∀ g, δ g ^ 6 = (key g : L g)) (N : ℕ)
    (caps : ∀ g, (NumberField.discr (L g)).natAbs ^ 6 ≤ N ^ Module.finrank ℚ (L g))
    (packets : ∀ g : Square, {p : WholeSquareHeronFixedTwist.Packet |
      WholeSquareHeronFixedTwist.Allowed (key g : ℚ) p}.Finite) : Finite Square := by
  classical
  let keys := (Finset.Icc (-(N:ℤ)) (N:ℤ)).filter (fun d => ∃ g : Square, key g = d)
  have covers (g : Square) : key g ∈ keys := by
    have cap := physical_class_cap g (roots g) (caps g)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, g, rfl⟩
  have pf (d : ℤ) (hd : d ∈ keys) : {p : WholeSquareHeronFixedTwist.Packet |
      WholeSquareHeronFixedTwist.Allowed (d : ℚ) p}.Finite := by
    obtain ⟨g, rfl⟩ := (Finset.mem_filter.mp hd).2
    exact packets g
  let roster (d : ℤ) := if hd : d ∈ keys then (pf d hd).toFinset else ∅
  apply (WholeSquareHeronGlobalMenu.menu_count keys roster covers ?_).1
  intro d hd p hp
  simpa [roster, hd] using hp

#print axioms finite_of_field_caps
#print axioms weighted_discriminant
#print axioms weight_digit
#print axioms signed_digit
#print axioms physical_discriminant
#print axioms physical_class_cap
#print axioms radical_discriminant
#print axioms sixth_free_denominator
#print axioms integral_radical_ratio
#print axioms integral_trace_quotient

end OMA.SemiMagicCubes.WholeSquareHeronRadicalDifferent
