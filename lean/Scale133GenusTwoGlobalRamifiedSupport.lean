import Scale133GenusTwoGlobalSUnitBound
import Mathlib.NumberTheory.RamificationInertia.Valuation

/-! The three primes common to S and the base radicand force ramification index
divisible by three, improving the quantitative global bounds. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitBound

open NumberField IsDedekindDomain Scale133Local
open scoped BigOperators

noncomputable section

abbrev ramified (i : Fin 9) := i=2 ∨ i=4 ∨ i=5
abbrev fiberCap (i : Fin 9) : ℕ := if ramified i then 3 else 9

theorem radicand_factors : ∀ i : Fin 9, ramified i →
    (primes i:ℤ)*(152551 / primes i:ℤ)=152551 ∧ ¬(primes i:ℤ) ∣ 152551 / primes i := by
  decide +kernel

abbrev basePrime (i : Fin 9) : HeightOneSpectrum ℤ :=
  ⟨rationalIdeal i,(maximal_rational i).isPrime,rational_nz i⟩

theorem radicand_valuation (i : Fin 9) (hi : ramified i) :
    (basePrime i).intValuation (152551:ℤ)=WithZero.exp (-1:ℤ) := by
  have p := radicand_factors i hi
  have val := (basePrime i).intValuation_singleton
    (by exact_mod_cast (primes_spec.1 i).ne_zero : (primes i:ℤ)≠0) rfl
  have out : (152551/(primes i:ℤ))∉(basePrime i).asIdeal := fun h => p.2 (Ideal.mem_span_singleton.mp h)
  conv_lhs => rw [←p.1,map_mul,val,HeightOneSpectrum.intValuation_eq_one_iff.mpr out,mul_one]

theorem three_dvd_ramification (i : Fin 9) (hi : ramified i) (q : Above i) :
    3 ∣ q.val.ramificationIdx ℤ := by
  let v : V := ⟨q.val,q.2.1,Ideal.ne_bot_of_mem_primesOver (rational_nz i) q.2⟩
  let : v.asIdeal.LiesOver (basePrime i).asIdeal := q.2.2
  have eq := HeightOneSpectrum.intValuation_liesOver (basePrime i) v (152551:ℤ)
  rw [radicand_valuation i hi,Ideal.ramificationIdx'_eq_ramificationIdx _ _ (rational_nz i)] at eq
  let t := ι (AdjoinRoot.root defining)
  have ht : t^3=(152551:L) := by simpa only [t,map_pow,map_ofNat] using congrArg ι radicand
  have val : (v.valuation L t)^3=v.intValuation (algebraMap ℤ R (152551:ℤ)) := by
    rw [←map_pow,ht,←HeightOneSpectrum.valuation_of_algebraMap (K:=L)]
    apply congrArg (v.valuation L)
    change (152551:L)=(algebraMap R L) ((algebraMap ℤ R) 152551)
    rw [map_ofNat (algebraMap ℤ R),map_ofNat (algebraMap R L)]
  have e := congrArg WithZero.log (eq.trans val.symm)
  rw [WithZero.log_pow,WithZero.log_exp,WithZero.log_pow] at e
  change (q.val.ramificationIdx ℤ) • (-1:ℤ)=3 • WithZero.log (v.valuation L t) at e
  simp only [nsmul_eq_mul] at e
  omega

theorem ramified_fiber (i : Fin 9) (hi : ramified i) : Fintype.card (Above i) ≤ 3 := by
  have : (rationalIdeal i).IsMaximal := maximal_rational i
  have h : ∑ _ : Above i, 3 ≤ ∑ q : Above i, q.val.ramificationIdx ℤ*q.val.inertiaDeg ℤ := by
    apply Finset.sum_le_sum
    intro q _
    have := q.2.1
    have low := Nat.le_of_dvd (q.val.ramificationIdx_pos ℤ) (three_dvd_ramification i hi q)
    exact low.trans (Nat.le_mul_of_pos_right _ (q.val.inertiaDeg_pos ℤ))
  rw [Ideal.sum_ramification_inertia_eq_finrank (rationalIdeal i) R,RingOfIntegers.rank,cubic_absolute_degree] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  omega

theorem support_bound63 : Nat.card support≤63 := by
  calc Nat.card support ≤ Nat.card (Σ i : Fin 9, Above i) := Nat.card_le_card_of_injective _ overEmbedding.injective
       _ = ∑ i : Fin 9, Fintype.card (Above i) := by rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
       _ ≤ ∑ i : Fin 9, fiberCap i := by
         apply Finset.sum_le_sum
         intro i _
         by_cases h : ramified i
         · simpa only [fiberCap,if_pos h] using ramified_fiber i h
         · simpa only [fiberCap,if_neg h] using above_bound i
       _ = 63 := by decide +kernel

theorem ramified_sUnit_bound : Nat.card sUnitClasses≤2^66 :=
  sUnit_bound.trans ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) support_bound63)).trans (by decide))

theorem ramified_candidate_bound : Nat.card rawCandidates≤2^66*Nat.card idealTwo :=
  candidate_bound.trans <| Nat.mul_le_mul_right _ (show 8*2^Nat.card support≤2^66 from
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) support_bound63)).trans (by decide))

theorem ramified_after151 : Nat.card (At151.restricted At151.noTests) ≤ 2^65*Nat.card idealTwo := by
  have h := At151.half_bound
  change 2*Nat.card (At151.restricted At151.noTests)≤Nat.card rawCandidates at h
  have b := ramified_candidate_bound
  omega

theorem ramified_quotient_bound : Nat.card (G ⧸ twice G) ≤ 2^65*Nat.card idealTwo := by
  let : Finite (At151.restricted At151.noTests) := Finite.of_injective
    (fun q : At151.restricted At151.noTests => (⟨q.val,q.2.1⟩ : rawCandidates))
    (fun _ _ h => Subtype.ext (congrArg (fun z : rawCandidates => z.val) h))
  exact (Nat.card_le_card_of_injective kummerRestricted kummerRestricted.injective).trans ramified_after151

theorem quotient_finite : Finite (G ⧸ twice G) :=
  Finite.of_injective (descent_embedding At151.noTests) (descent_embedding At151.noTests).injective

#print axioms quotient_finite
#print axioms radicand_factors
#print axioms radicand_valuation
#print axioms three_dvd_ramification
#print axioms ramified_fiber
#print axioms support_bound63
#print axioms ramified_sUnit_bound
#print axioms ramified_candidate_bound
#print axioms ramified_after151
#print axioms ramified_quotient_bound

#print axioms coordinatesProduct
#print axioms extUnit
#print axioms normUnit
#print axioms normSq
#print axioms fieldUnit
#print axioms unitClass
#print axioms ordinary
#print axioms finiteAbove
#print axioms supportFinite
#print axioms halfExps
#print axioms half
#print axioms rep
#print axioms parity
#print axioms fieldNormSq
#print axioms anchor
#print axioms label
#print axioms sUnitClasses
#print axioms sRep
#print axioms sVector
#print axioms sLabel

end
end OMA.SemiMagicCubes.Scale133Global.UnitBound
