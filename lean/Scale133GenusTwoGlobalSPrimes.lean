import Scale133GenusTwoGlobalUnitNorm
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! A finite index set for the exceptional prime ideals in the degree-nine field. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitBound

open NumberField IsDedekindDomain
open scoped BigOperators

noncomputable section

abbrev R := 𝓞 L
abbrev V := HeightOneSpectrum R
abbrev support := {v : V // (bad:R)∈v.asIdeal}
abbrev primes : Fin 9 → ℕ := ![2,3,7,13,31,37,61,151,631]
abbrev rationalIdeal (i : Fin 9) := Ideal.span ({(primes i:ℤ)} : Set ℤ)

theorem primes_spec : (∀ i, Nat.Prime (primes i)) ∧ ∏ i, primes i=bad := by decide +kernel

theorem maximal_rational (i : Fin 9) : (rationalIdeal i).IsMaximal := by
  have hp := Int.prime_iff_natAbs_prime.mpr (by simpa using primes_spec.1 i : (primes i:ℤ).natAbs.Prime)
  exact ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal (by simpa using hp.ne_zero)

theorem rational_nz (i : Fin 9) : rationalIdeal i≠0 := by
  simpa [rationalIdeal,Ideal.zero_eq_bot] using (primes_spec.1 i).ne_zero

theorem prime_above (i : Fin 9) (v : V) :
    (primes i:R)∈v.asIdeal ↔ v.asIdeal∈(rationalIdeal i).primesOver R := by
  let : (rationalIdeal i).IsMaximal := maximal_rational i
  have md : Ideal.map (algebraMap ℤ R) (rationalIdeal i)=Ideal.span { (primes i:R) } := by
    simp [rationalIdeal,Ideal.map_span]
  change _ ↔ v.asIdeal.IsPrime ∧ v.asIdeal.LiesOver (rationalIdeal i)
  simp only [v.isPrime,true_and,Ideal.liesOver_iff_dvd_map v.isPrime.ne_top,md,
    Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]

theorem exists_above (v : support) : ∃ i : Fin 9, v.val.asIdeal∈(rationalIdeal i).primesOver R := by
  obtain ⟨v,e⟩ := v
  rw [←primes_spec.2,Nat.cast_prod] at e
  obtain ⟨i,_,h⟩ := Ideal.IsPrime.prod_mem_iff.mp e
  exact ⟨i,(prime_above i _).mp h⟩

abbrev Above (i : Fin 9) := (rationalIdeal i).primesOver R

instance finiteAbove (i : Fin 9) : Fintype (Above i) := by
  have : (rationalIdeal i).IsMaximal := maximal_rational i
  exact Set.Finite.fintype (IsDedekindDomain.primesOver_finite (rationalIdeal i) R)

theorem above_bound (i : Fin 9) : Fintype.card (Above i)≤9 := by
  have : (rationalIdeal i).IsMaximal := maximal_rational i
  let p := rationalIdeal i
  calc Fintype.card (Above i) = ∑ _ : Above i, 1 := by simp
       _ ≤ ∑ q : Above i, q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ := by
         apply Finset.sum_le_sum
         intro q _
         have := q.2.1
         exact Nat.mul_pos (q.val.ramificationIdx_pos ℤ) (q.val.inertiaDeg_pos ℤ)
       _ = 9 := by rw [Ideal.sum_ramification_inertia_eq_finrank p R,RingOfIntegers.rank,cubic_absolute_degree]

def overEmbedding : support ↪ Σ i : Fin 9, Above i where
  toFun v := ⟨(exists_above v).choose,⟨v.val.asIdeal,(exists_above v).choose_spec⟩⟩
  inj' _ _ h := Subtype.ext (HeightOneSpectrum.ext_iff.mpr (congrArg (fun z : Σ i : Fin 9, Above i => z.2.val) h))

instance supportFinite : Finite support := Finite.of_injective _ overEmbedding.injective

theorem support_bound : Nat.card support≤81 := by
  calc Nat.card support ≤ Nat.card (Σ i : Fin 9, Above i) := Nat.card_le_card_of_injective _ overEmbedding.injective
       _ = ∑ i : Fin 9, Fintype.card (Above i) := by rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
       _ ≤ ∑ _ : Fin 9, 9 := Finset.sum_le_sum (fun i _ => above_bound i)
       _ = 81 := by decide

#print axioms primes_spec
#print axioms maximal_rational
#print axioms rational_nz
#print axioms prime_above
#print axioms exists_above
#print axioms above_bound
#print axioms overEmbedding
#print axioms support_bound

end
end OMA.SemiMagicCubes.Scale133Global.UnitBound
