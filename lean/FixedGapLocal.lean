import SimultaneousLocal

/-! With fixed integer offsets, a single positive rational base gives local cube
roots at every place in a prescribed finite set. -/

namespace OMA.SemiMagicCubes.FixedGapLocal

/-- The local unit near 1 that occurs after clearing the cube denominator. -/
theorem unit_cube {p W : ℕ} [hp : Fact p.Prime] (hd : p ∣ W) (n : ℤ) :
    ∃ x : ℤ_[p], x ^ 3 = ((1 + (W : ℤ) ^ 3 * n : ℤ) : ℤ_[p]) := by
  obtain ⟨k, rfl⟩ := hd
  by_cases h3 : p = 3
  · subst p
    convert SimultaneousLocal.cube_one_add_nine (3 * (k : ℤ) ^ 3 * n) using 3
    push_cast
    ring
  · apply SixGapSharpness.cube_of_mod_p (a := 1)
    · simp only [one_pow, mul_one]
      exact_mod_cast (show ¬p ∣ 3 from fun h =>
        h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h))
    · refine ⟨-(p : ℤ) ^ 2 * (k : ℤ) ^ 3 * n, ?_⟩
      push_cast
      ring

/-- One local field contains cube roots of the entire translate of the integers. -/
theorem translated_integer_cube {p W : ℕ} [Fact p.Prime] (hW : 0 < W) (hd : p ∣ W)
    (n : ℤ) : ∃ x : ℚ_[p], x ^ 3 = ((W : ℚ_[p])⁻¹) ^ 3 + n := by
  obtain ⟨u, hu⟩ := unit_cube hd n
  have hv : (u : ℚ_[p]) ^ 3 = 1 + (W : ℚ_[p]) ^ 3 * n := by
    have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hu
    simpa using h
  have hn : (W : ℚ_[p]) ≠ 0 := by exact_mod_cast hW.ne'
  refine ⟨(u : ℚ_[p]) / W, ?_⟩
  rw [div_pow, hv]
  field_simp

/-- One positive rational cube base works for all integer offsets at once and for
every prime in the finite set. Its denominator parameter can be arbitrarily large. -/
theorem fixed_offsets_finite (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (L : ℕ) :
    ∃ W : ℕ, L < W ∧ ∀ p ∈ S, ∀ _ : Fact p.Prime, ∀ n : ℤ,
      ∃ x : ℚ_[p], x ^ 3 = ((((W : ℚ)⁻¹) ^ 3 + n : ℚ) : ℚ_[p]) := by
  let m := ∏ p ∈ S, p
  have hm : 0 < m := Finset.prod_pos (fun p hp => (hS p hp).pos)
  refine ⟨(L + 1) * m, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right (L+1) hm
    omega
  · intro p hp inst n
    have hdiv : p ∣ (L+1) * m := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
    obtain ⟨x, hx⟩ := translated_integer_cube (p := p) (by positivity) hdiv n
    refine ⟨x, ?_⟩
    push_cast at hx ⊢
    exact hx

/-- The same rational base works for a finite set of rational offsets and a finite
set of primes. Clearing the offsets uses the cube of their common denominator. -/
theorem rational_offsets_finite (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (offsets : Finset ℚ) (L : ℕ) :
    ∃ B : ℕ, L < B ∧ ∀ p ∈ S, ∀ _ : Fact p.Prime, ∀ d ∈ offsets,
      ∃ x : ℚ_[p], x^3 = ((((B : ℚ)⁻¹)^3 + d : ℚ) : ℚ_[p]) := by
  let D := ∏ d ∈ offsets, d.den
  have hD : 0 < D := Finset.prod_pos fun d _ => d.den_pos
  obtain ⟨W, hW, roots⟩ := fixed_offsets_finite S hS L
  refine ⟨W*D, lt_of_lt_of_le hW (Nat.le_mul_of_pos_right _ hD), ?_⟩
  intro p hp inst d hd
  obtain ⟨k, hk⟩ : d.den ∣ D := Finset.dvd_prod_of_mem _ hd
  let n : ℤ := d.num*k*D^2
  have cleared : (n : ℚ) = d*(D:ℚ)^3 := by
    change ((d.num*(k:ℤ)*(D:ℤ)^2 : ℤ) : ℚ) = _
    push_cast
    rw [← Rat.mul_den_eq_num, hk]
    push_cast
    ring
  obtain ⟨u, hu⟩ := roots p hp inst n
  refine ⟨u / D, ?_⟩
  rw [div_pow, hu]
  have e : (((W:ℚ)⁻¹)^3 + n)/(D:ℚ)^3 = (((W*D:ℕ):ℚ)⁻¹)^3 + d := by
    rw [cleared]
    push_cast
    field_simp
  exact_mod_cast e

#print axioms rational_offsets_finite
#print axioms unit_cube
#print axioms translated_integer_cube
#print axioms fixed_offsets_finite

end OMA.SemiMagicCubes.FixedGapLocal
