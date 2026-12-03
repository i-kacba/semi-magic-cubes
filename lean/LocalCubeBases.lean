import NineCellLocalControl
import PrimitiveShapeScale

/-! The bases of a translated cube pattern over a local field once all integral
bases have been excluded. The generic result includes the prime 3. -/

namespace OMA.SemiMagicCubes.LocalCubeBases

open NineCellLocalControl PairwiseScaleControl

/-- Adding any integral offset to a nonintegral cube preserves cubeness. -/
theorem translate_nonintegral_cube {p : ℕ} [hp : Fact p.Prime] {a : ℚ_[p]}
    (ha : 1 < ‖a‖) (d : ℤ_[p]) : ∃ z : ℚ_[p], z ^ 3 = a ^ 3 + d := by
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hi : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ ha
  let v : ℤ_[p] := ⟨a⁻¹, hi.le⟩
  have hv : ‖v‖ < 1 := hi
  have hu : ‖v ^ 3 * d‖ ≤ ‖v‖ ^ 3 := by
    rw [norm_mul, norm_pow]
    simpa using mul_le_mul_of_nonneg_left (PadicInt.norm_le_one d) (pow_nonneg (norm_nonneg v) 3)
  have he : ‖v ^ 3 * d‖ < ‖(3 : ℤ_[p])‖ ^ 2 := by
    by_cases h3 : p = 3
    · subst p
      have hv3 : ‖v‖ ≤ (3 : ℝ)⁻¹ := by
        have h := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (v : ℚ_[3]) 0).mp
          (by rw [zpow_zero, ← PadicInt.norm_def]; exact hv)
        rw [← PadicInt.norm_def] at h
        norm_num at h
        simpa only [one_div] using h
      have hthree : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 3)
      rw [hthree]
      exact hu.trans_lt ((pow_le_pow_left₀ (norm_nonneg v) hv3 3).trans_lt (by norm_num))
    · have h3u : ‖(3 : ℤ_[p])‖ = 1 := by
        apply SixGapSharpness.norm_int_eq_one (z := 3)
        exact_mod_cast (show ¬ p ∣ 3 from fun h =>
          h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h))
      rw [h3u, one_pow]
      exact hu.trans_lt (pow_lt_one₀ (norm_nonneg v) hv (by decide))
  obtain ⟨root, hr⟩ := SixGapSharpness.hensel_cube (a := (1 : ℤ_[p])) (u := 1 + v ^ 3 * d)
    (by simpa using he)
  have hh := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hr
  simp only [PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_mul] at hh
  change (root : ℚ_[p]) ^ 3 = 1 + (a⁻¹)^3 * (d : ℚ_[p]) at hh
  refine ⟨a * root, ?_⟩
  rw [mul_pow, hh]
  field_simp

private theorem root_integral {p : ℕ} [Fact p.Prime] {z : ℚ_[p]}
    (h : ‖z ^ 3‖ ≤ 1) : ‖z‖ ≤ 1 := by
  by_contra! hz
  rw [norm_pow] at h
  exact (not_lt_of_ge h) (one_lt_pow₀ hz (by decide))

/-- For any nonempty family of integral offsets admitting no simultaneous integral
translation, the field bases are exactly the cubes of nonintegral elements. -/
theorem field_bases {p : ℕ} [Fact p.Prime] {ι : Type*} (d : ι → ℤ_[p]) (i₀ : ι)
    (hno : ∀ b : ℤ_[p], (∀ i, ∃ z : ℤ_[p], z ^ 3 = b + d i) → False) (t : ℚ_[p]) :
    (∀ i, ∃ z : ℚ_[p], z ^ 3 = t + (d i : ℚ_[p])) ↔
      ∃ a : ℚ_[p], 1 < ‖a‖ ∧ a ^ 3 = t := by
  constructor
  · intro h
    have ht : 1 < ‖t‖ := by
      by_contra! ht
      apply hno ⟨t, ht⟩
      intro i
      obtain ⟨z, hz⟩ := h i
      have hzi := root_integral (z := z) (hz ▸ (Padic.nonarchimedean _ _).trans
        (max_le ht (d i).2))
      exact ⟨⟨z, hzi⟩, PadicInt.ext hz⟩
    obtain ⟨z, hz⟩ := h i₀
    have hz' : z ^ 3 + (-(d i₀) : ℤ_[p]) = t := by simp [hz]
    have hzn : 1 < ‖z‖ := by
      by_contra! hn
      have hle : ‖z ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn
      exact ht.not_ge (hz' ▸ (Padic.nonarchimedean _ _).trans (max_le hle (-(d i₀)).2))
    obtain ⟨a, ha⟩ := translate_nonintegral_cube hzn (-(d i₀))
    have hat := ha.trans hz'
    refine ⟨a, ?_, hat⟩
    by_contra! hle
    rw [← hat, norm_pow] at ht
    exact ht.not_ge (pow_le_one₀ (norm_nonneg _) hle)
  · rintro ⟨a, ha, rfl⟩ i
    exact translate_nonintegral_cube ha (d i)

local instance : Fact (Nat.Prime 6379) := ⟨by norm_num⟩

/-- Full classification of 6379-adic field bases for the scale-84 array. -/
theorem control_field (t : ℚ_[6379]) :
    (∀ i j, ∃ z : ℚ_[6379], z ^ 3 = t + (cell3 i j : ℚ_[6379])) ↔
      ∃ a : ℚ_[6379], 1 < ‖a‖ ∧ a ^ 3 = t := by
  have h := field_bases (p := 6379)
    (fun ij : Fin 3 × Fin 3 => (cell3 ij.1 ij.2 : ℤ_[6379])) (0, 0)
    (fun b h => nine_padic b 1 (by simp) fun i j => by simpa using h (i,j)) t
  simpa only [Prod.forall, PadicInt.coe_natCast] using h

/-- At every cube-free scale prime to 6379, every rational cell root must
have denominator divisible by 6379. The base denominator has three times
the 6379-adic exponent of a root denominator. -/
theorem control_root_den {T y : ℚ} {s d : ℕ} (ht : 0 < T) (hs : 0 < s)
    (free : ThreeRationalTranslates.CubeFree s) (hunit : ¬ 6379 ∣ s)
    (cells : ∀ i ∈ offsets, FourRectangles.Cube ((s : ℚ) * (T + i)))
    (hy : y ^ 3 = s * (T + d)) :
    T.den = s * y.den ^ 3 ∧ 6379 ∣ y.den := by
  have h0 : 0 ∈ offsets := by decide
  have hg : offsets.toFinset.gcd id = 1 := by decide +kernel
  have hb := PrimitiveShapeScale.cubefree_root_den h0 hg ht hs free cells hy
  have hbase := ((PrimitiveShapeScale.rational_scale_iff h0 hg ht (by exact_mod_cast hs)).mp cells).1
  have hd := scale_free_denominator hbase
  rw [hb] at hd
  have prime : Nat.Prime 6379 := Fact.out
  exact ⟨hb, prime.dvd_of_dvd_pow ((prime.dvd_mul.mp hd).resolve_left hunit)⟩

/-- At the scale used by the 24 pair witnesses this holds for every root, and
the normalized base denominator contains the corresponding full cube factor. -/
theorem scale84_denominator {T y : ℚ} {d : ℕ} (ht : 0 < T)
    (cells : ∀ i ∈ offsets, FourRectangles.Cube (84*(T+i))) (hy : y^3 = 84*(T+d)) :
    T.den = 84*y.den^3 ∧ 6379 ∣ y.den ∧ 84*6379^3 ∣ T.den := by
  have free : ThreeRationalTranslates.CubeFree 84 := by
    intro n hn hd
    have hle := Nat.le_of_dvd (by decide : 0 < 84) hd
    have hlt : n < 5 := by
      by_contra! h
      have big := Nat.pow_le_pow_left h 3
      omega
    interval_cases n <;> omega
  obtain ⟨hb, hd⟩ := control_root_den (s := 84) ht (by decide) free (by decide) cells hy
  exact ⟨hb, hd, hb ▸ Nat.mul_dvd_mul_left 84 (pow_dvd_pow_of_dvd hd 3)⟩

#print axioms translate_nonintegral_cube
#print axioms field_bases
#print axioms control_field
#print axioms control_root_den
#print axioms scale84_denominator

end OMA.SemiMagicCubes.LocalCubeBases
