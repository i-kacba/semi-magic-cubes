import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! Trace integrality of a sixth radical's inverse forces divisibility by
the different and a corresponding divisibility of the absolute discriminant. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronDifferentNorm

open NumberField

variable {L : Type*} [Field L] [NumberField L]

/-- An integral rational sixth power makes the radical integral. -/
def integralRadical {δ : L} {d : ℤ} (hpow : δ ^ 6 = (d : L)) : 𝓞 L :=
  ⟨δ, IsIntegral.of_pow (by decide : 0 < 6) (hpow.symm ▸ isIntegral_intCast d)⟩

/-- If the inverse radical pairs integrally with every algebraic integer
under the trace, its principal ideal divides the different. -/
theorem radical_ideal_dvd_different_of_trace {δ : L} {d : ℤ}
    (hδ : δ ≠ 0) (hpow : δ ^ 6 = (d : L))
    (htrace : ∀ z : 𝓞 L, ∃ k : ℤ, Algebra.trace ℚ L ((z : L) / δ) = (k : ℚ)) :
    Ideal.span ({integralRadical hpow} : Set (𝓞 L)) ∣ differentIdeal ℤ (𝓞 L) := by
  have hn : integralRadical hpow ≠ 0 := by
    intro hz
    exact hδ ((congrArg (algebraMap (𝓞 L) L) hz).trans (map_zero _))
  apply Ideal.dvd_iff_le.mpr
  rw [differentialIdeal_le_iff (K := ℚ) (L := L) (mt Ideal.span_singleton_eq_bot.mp hn),
    FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  change x ∈ FractionalIdeal.spanSingleton _ (algebraMap (𝓞 L) L (integralRadical hpow))⁻¹ at hx
  obtain ⟨z, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hx
  obtain ⟨k, hk⟩ := htrace z
  apply Submodule.mem_one.mpr
  refine ⟨k, ?_⟩
  change (k : ℚ) = Algebra.trace ℚ L (z • (algebraMap (𝓞 L) L (integralRadical hpow))⁻¹)
  rw [Algebra.smul_def, ← div_eq_mul_inv]
  exact hk.symm

/-- Taking ideal norms and the sixth power gives the exact divisibility
of natural absolute values. This step works for every number field. -/
theorem natAbs_pow_dvd_discr_pow_of_trace {δ : L} {d : ℤ}
    (hδ : δ ≠ 0) (hpow : δ ^ 6 = (d : L))
    (htrace : ∀ z : 𝓞 L, ∃ k : ℤ, Algebra.trace ℚ L ((z : L) / δ) = (k : ℚ)) :
    d.natAbs ^ Module.finrank ℚ L ∣ (NumberField.discr L).natAbs ^ 6 := by
  have hI := radical_ideal_dvd_different_of_trace hδ hpow htrace
  have hNorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hI)
  rw [Ideal.absNorm_span_singleton, NumberField.absNorm_differentIdeal L (𝓞 L)] at hNorm
  have hNorm6 := pow_dvd_pow_of_dvd hNorm 6
  have hIntegralPow : integralRadical hpow ^ 6 = (d : 𝓞 L) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow, map_intCast]
    exact hpow
  rw [← Int.natAbs_pow, ← map_pow, hIntegralPow] at hNorm6
  change (Algebra.norm ℤ (algebraMap ℤ (𝓞 L) d)).natAbs ∣ _ at hNorm6
  rwa [Algebra.norm_algebraMap, Int.natAbs_pow, RingOfIntegers.rank] at hNorm6

#print axioms radical_ideal_dvd_different_of_trace
#print axioms natAbs_pow_dvd_discr_pow_of_trace

end OMA.SemiMagicCubes.WholeSquareHeronDifferentNorm
