import BoundedGapDenominators

/-!
# `X³ + Y³ = p q Z³` by Eisenstein descent

This file formalizes the descent of [eight_cube_gap_exclusion.md](eight_cube_gap_exclusion.md).
Let `p, q` be primes with `p ≡ 5` and `q ≡ 2 (mod 9)`. Then `A³ + B³ = p q C³` has no integer
solution with `C ≠ 0` (`no_solution`). For `p = 5`, `q = 5856689` this rules out two rational
cubes differing by `234267560 = 2³·5·5856689`, which is the cube gap between the cells
`(2,0)` and `(0,2)` of the eight-cube gap tuple (`eight_cube_no_rational_grid`).

The proof works in `𝓞 K` for `K = ℚ(ζ₃)`, which Mathlib proves is a PID.
-/

namespace OMA.SemiMagicCubes.EightCubeDescent

open OMA.SemiMagicCubes RationalGapDenominator

/-! ## Integer lemmas -/

section Integers

/-- `X³ ∣ d Y³` with `d` squarefree gives `X ∣ Y`. -/
lemma dvd_of_cube_dvd {d X Y : ℤ} (hd : Squarefree d) (h : X ^ 3 ∣ d * Y ^ 3) : X ∣ Y := by
  by_cases hXY : Int.gcd X Y = 0
  · rw [Int.gcd_eq_zero_iff] at hXY
    obtain ⟨rfl, rfl⟩ := hXY
    exact dvd_refl 0
  obtain ⟨g, X', Y', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Nat.pos_of_ne_zero hXY)
  have hg0 : ((g : ℤ)) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hg.ne')
  have h' : X' ^ 3 ∣ d * Y' ^ 3 := by
    have h2 : X' ^ 3 * (g : ℤ) ^ 3 ∣ d * Y' ^ 3 * (g : ℤ) ^ 3 := by
      have e1 : (X' * g) ^ 3 = X' ^ 3 * (g : ℤ) ^ 3 := by ring
      have e2 : d * (Y' * g) ^ 3 = d * Y' ^ 3 * (g : ℤ) ^ 3 := by ring
      rw [← e1, ← e2]; exact h
    exact (mul_dvd_mul_iff_right hg0).mp h2
  have hc : IsCoprime (X' ^ 3) (Y' ^ 3) := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow
  have h3 : X' ^ 3 ∣ d := hc.dvd_of_dvd_mul_right h'
  have hu : IsUnit X' := hd X' (dvd_trans ⟨X', by ring⟩ h3)
  exact mul_dvd_mul_right hu.dvd _

/-- In a coprime factorization `T·S = D·E·W³` with `D ∣ T` and `E` coprime to `T`, the part
`T / D` is a cube. -/
lemma cube_part {T S D E W : ℤ} (h : T * S = D * E * W ^ 3) (hTS : IsCoprime T S) (hD : D ∣ T)
    (hE : IsCoprime E T) (hD0 : D ≠ 0) (hE0 : E ≠ 0) : ∃ t, T = D * t ^ 3 := by
  obtain ⟨T₁, rfl⟩ := hD
  have h1 : T₁ * S = E * W ^ 3 := by
    have : D * (T₁ * S) = D * (E * W ^ 3) := by linear_combination h
    exact mul_left_cancel₀ hD0 this
  have hE1 : IsCoprime E T₁ := hE.of_mul_right_right
  obtain ⟨S₁, rfl⟩ : E ∣ S := hE1.dvd_of_dvd_mul_left ⟨W ^ 3, h1⟩
  have h2 : T₁ * S₁ = W ^ 3 := by
    have : E * (T₁ * S₁) = E * W ^ 3 := by linear_combination h1
    exact mul_left_cancel₀ hE0 this
  have hc : IsCoprime T₁ S₁ := hTS.of_mul_left_right.of_mul_right_right
  obtain ⟨t, ht⟩ := exists_associated_pow_of_mul_eq_pow' hc h2
  rcases Int.associated_iff.mp ht with h3 | h3
  · exact ⟨t, by rw [h3]⟩
  · exact ⟨-t, by rw [show T₁ = -t ^ 3 by linarith]; ring⟩

/-- `3 ∣ x` read in `ZMod 9`. -/
lemma three_dvd_iff (x : ℤ) : (3 : ℤ) ∣ x ↔ (3 : ZMod 9) * (x : ZMod 9) = 0 := by
  have e : (3 : ZMod 9) * (x : ZMod 9) = ((3 * x : ℤ) : ZMod 9) := by push_cast; ring
  rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h; exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mpr h |>.trans (by norm_num)
  · intro h
    have h' : (3 : ℤ) * 3 ∣ 3 * x := by simpa using h
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h'

/-- Sums of three cubes with coefficients `5, 2, 1` in some order are nonzero modulo 9 when at most
one root is divisible by 3. -/
lemma mod9_split : ∀ x y z : ZMod 9, (3 * x ≠ 0 ∨ 3 * y ≠ 0) → (3 * x ≠ 0 ∨ 3 * z ≠ 0) →
    (3 * y ≠ 0 ∨ 3 * z ≠ 0) →
    5 * x ^ 3 ≠ 2 * y ^ 3 + 1 * z ^ 3 ∧ 5 * x ^ 3 ≠ 1 * y ^ 3 + 2 * z ^ 3 ∧
    2 * x ^ 3 ≠ 5 * y ^ 3 + 1 * z ^ 3 ∧ 2 * x ^ 3 ≠ 1 * y ^ 3 + 5 * z ^ 3 ∧
    1 * x ^ 3 ≠ 5 * y ^ 3 + 2 * z ^ 3 ∧ 1 * x ^ 3 ≠ 2 * y ^ 3 + 5 * z ^ 3 := by
  decide

/-- With `d ≡ 1 (mod 9)` and `3 ∤ C`, the roots `A, B` cannot be congruent units mod 3. -/
lemma mod9_unit : ∀ a b c : ZMod 9, 3 * (a - b) = 0 → 3 * a ≠ 0 → 3 * c ≠ 0 →
    a ^ 3 + b ^ 3 ≠ c ^ 3 := by
  decide

end Integers

/-! ## Eisenstein integers -/

section Eisenstein

open NumberField IsCyclotomicExtension.Rat.Three

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma eta_rel : (η : 𝓞 K) ^ 2 + η + 1 = 0 := eta_sq_add_eta_add_one hζ

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma eta_cube : (η : 𝓞 K) ^ 3 = 1 := hζ.toInteger_cube_eq_one

/-- Every element of `𝓞 K` is `a + b η`. -/
lemma coords (x : 𝓞 K) : ∃ a b : ℤ, x = a + b * η := by
  obtain ⟨f, hf, hx⟩ := hζ.integralPowerBasis.exists_eq_aeval x
  rw [hζ.integralPowerBasis_dim, Nat.totient_prime Nat.prime_three] at hf
  have hf' := Polynomial.eq_X_add_C_of_natDegree_le_one (show f.natDegree ≤ 1 by omega)
  rw [hf', hζ.integralPowerBasis_gen] at hx
  refine ⟨f.coeff 0, f.coeff 1, ?_⟩
  rw [hx]
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
  ring

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- The norm form. -/
lemma norm_eq (a b : ℤ) :
    ((a : 𝓞 K) + b * η) * (a + b * η ^ 2) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K) := by
  push_cast
  linear_combination (a * b : 𝓞 K) * eta_rel hζ + (b ^ 2 : 𝓞 K) * eta_cube hζ

omit [IsCyclotomicExtension {3} ℚ K] in
lemma coords_unique {a b : ℤ} (h : (a : 𝓞 K) + b * η = 0) : a = 0 ∧ b = 0 := by
  have h1 := norm_eq hζ a b
  rw [h, zero_mul] at h1
  have h2 : a ^ 2 - a * b + b ^ 2 = 0 := by exact_mod_cast h1.symm
  have h3 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linear_combination 4 * h2
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  have hb' : b = 0 := pow_eq_zero_iff (by norm_num) |>.mp hb
  subst hb'
  have ha : (2 * a) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a)]
  have ha' : 2 * a = 0 := pow_eq_zero_iff (by norm_num) |>.mp ha
  exact ⟨by omega, rfl⟩

/-- Divisibility by a rational integer is coordinatewise. -/
lemma int_dvd_iff (n a b : ℤ) : (n : 𝓞 K) ∣ a + b * η ↔ n ∣ a ∧ n ∣ b := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨c, e, rfl⟩ := coords hζ z
    have h0 : ((a - n * c : ℤ) : 𝓞 K) + ((b - n * e : ℤ) : 𝓞 K) * η = 0 := by
      push_cast; linear_combination hz
    obtain ⟨h1, h2⟩ := coords_unique hζ h0
    exact ⟨⟨c, by linarith⟩, ⟨e, by linarith⟩⟩
  · rintro ⟨⟨c, rfl⟩, ⟨e, rfl⟩⟩
    exact ⟨c + e * η, by push_cast; ring⟩

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma three_eq : (3 : 𝓞 K) = -η ^ 2 * (η - 1) ^ 2 := by
  linear_combination (η - 2) * eta_cube hζ + eta_rel hζ

omit [IsCyclotomicExtension {3} ℚ K] in
lemma lam_ne_zero : (η : 𝓞 K) - 1 ≠ 0 := by
  intro h
  have h3 := three_eq hζ
  rw [h] at h3
  simp at h3

/-! ### The cube character modulo an inert prime `p ≡ 5 (mod 18)` -/

variable {p : ℕ}

lemma fermat_int (hp : p.Prime) (z : ℤ) : (p : ℤ) ∣ z ^ p - z := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

lemma fermat_int' (hp : p.Prime) {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) : (p : ℤ) ∣ z ^ (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card_sub_one_eq_one, sub_self]
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

include hζ in
lemma quot_nontrivial (hp5 : 5 ≤ p) : Nontrivial (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) := by
  rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
  intro hu
  have h1 : ((p : ℤ) : 𝓞 K) ∣ ((1 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * η := by
    simpa using hu.dvd
  have := Int.le_of_dvd one_pos ((int_dvd_iff hζ _ _ _).mp h1).1
  omega

lemma eta_ne_one (hp5 : 5 ≤ p) :
    Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) η ≠ 1 := by
  intro h
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  have h2 : (p : 𝓞 K) ∣ 3 := by
    rw [three_eq hζ]; exact (dvd_pow h two_ne_zero).mul_left _
  have h3 : ((p : ℤ) : 𝓞 K) ∣ ((3 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * η := by simpa using h2
  have := Int.le_of_dvd (by norm_num) ((int_dvd_iff hζ _ _ _).mp h3).1
  omega

/-- The cube character `x ↦ x^m`, `m = (p² − 1)/3`, evaluated on `u (η − 1)^e γ³ = A + B η`
with `p ∣ A + B`. -/
lemma char_eq (hp : p.Prime) (hp18 : p % 18 = 5) {A B : ℤ} (hpM : (p : ℤ) ∣ A + B)
    (hpB : ¬ (p : ℤ) ∣ B) (u γ : 𝓞 K) (e : ℕ)
    (h : (A : 𝓞 K) + B * η = u * (η - 1) ^ e * γ ^ 3) :
    ∃ m : ℕ, ∃ c : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}, (c = 0 ∨ c = 1) ∧ Even m ∧
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) η =
        Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) u ^ m *
          Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) η ^ e * c ∧
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) η ^ m =
        Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) η ^ 2 := by
  set ρ := Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) with hρ
  obtain ⟨k, hk⟩ : ∃ k, p = 18 * k + 5 := ⟨p / 18, by omega⟩
  set E := ρ η with hE
  have hE3 : E ^ 3 = 1 := by rw [hE, ← map_pow, eta_cube hζ, map_one]
  have hp0 : (p : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) = 0 := by
    rw [← map_natCast ρ, hρ, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hzero : ∀ z : ℤ, (p : ℤ) ∣ z → ((z : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) = 0 := by
    rintro z ⟨c, rfl⟩
    push_cast; rw [hp0, zero_mul]
  have hferm : ∀ z : ℤ, ((z : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) ^ p = z := by
    intro z
    have := hzero _ (fermat_int hp z)
    push_cast at this
    exact sub_eq_zero.mp this
  have hferm' : ∀ z : ℤ, ¬ (p : ℤ) ∣ z →
      ((z : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) ^ (18 * k + 4) = 1 := by
    intro z hz
    have := hzero _ (fermat_int' hp hz)
    rw [show p - 1 = 18 * k + 4 by omega] at this
    push_cast at this
    exact sub_eq_zero.mp this
  -- the exponent `m = 2 (3k+1) (18k+4)`
  refine ⟨2 * ((3 * k + 1) * (18 * k + 4)), ?_⟩
  set t := 18 * k ^ 2 + 10 * k + 1 with ht
  have hj : (3 * k + 1) * (18 * k + 4) = 3 * t + 1 := by rw [ht]; ring
  have hEm : E ^ (2 * ((3 * k + 1) * (18 * k + 4))) = E ^ 2 := by
    rw [hj, show 2 * (3 * t + 1) = 3 * (2 * t) + 2 by ring, pow_add, pow_mul, hE3, one_pow,
      one_mul]
  -- character of `η − 1`
  have hlam : ρ (η - 1) ^ (2 * ((3 * k + 1) * (18 * k + 4))) = E := by
    have hsq : ρ (η - 1) ^ 2 = ((-3 : ℤ) : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) * E := by
      rw [← map_pow, show (η - 1) ^ 2 = ((-3 : ℤ) : 𝓞 K) * η by
        push_cast; linear_combination eta_rel hζ, map_mul, map_intCast]
    have h3 : ¬ (p : ℤ) ∣ -3 := by
      intro h3
      have := Int.le_of_dvd (by norm_num) (dvd_neg.mp h3)
      omega
    rw [pow_mul, hsq, mul_pow, show (3 * k + 1) * (18 * k + 4) = (18 * k + 4) * (3 * k + 1) by
      ring, pow_mul, hferm' _ h3, one_pow, one_mul, show (18 * k + 4) * (3 * k + 1) = 3 * t + 1
      by rw [ht]; ring, pow_add, pow_mul, hE3, one_pow, one_mul, pow_one]
  -- character of `B`
  have hB : ((B : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) ^ (2 * ((3 * k + 1) * (18 * k + 4))) = 1 := by
    rw [show 2 * ((3 * k + 1) * (18 * k + 4)) = (18 * k + 4) * (2 * (3 * k + 1)) by ring,
      pow_mul, hferm' _ hpB, one_pow]
  -- character of `γ³`
  obtain ⟨a, b, rfl⟩ := coords hζ γ
  have hfrob : ρ ((a : 𝓞 K) + b * η) ^ p = ρ ((a : 𝓞 K) + b * η ^ 2) := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (a : 𝓞 K) (b * η)
    have hη : (η : 𝓞 K) ^ p = η ^ 2 := by
      rw [hk, show 18 * k + 5 = 3 * (6 * k + 1) + 2 by ring, pow_add, pow_mul, eta_cube hζ,
        one_pow, one_mul]
    rw [← map_pow, hr, mul_pow, hη]
    simp only [map_add, map_mul, map_pow, map_intCast, map_natCast, hp0, zero_mul, add_zero]
    rw [hferm, hferm]
  have hp1 : ρ ((a : 𝓞 K) + b * η) ^ (p + 1) =
      (((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) := by
    rw [pow_succ, hfrob, ← map_mul, mul_comm ((a : 𝓞 K) + b * η ^ 2), norm_eq hζ, map_intCast]
  have hnorm : ρ ((a : 𝓞 K) + b * η) ^ (3 * (2 * ((3 * k + 1) * (18 * k + 4)))) =
      (((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) ^ (18 * k + 4) := by
    rw [show 3 * (2 * ((3 * k + 1) * (18 * k + 4))) = (p + 1) * (18 * k + 4) by rw [hk]; ring,
      pow_mul, hp1]
  set M := 2 * ((3 * k + 1) * (18 * k + 4)) with hM
  refine ⟨(((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) ^ (18 * k + 4), ?_,
    ⟨(3 * k + 1) * (18 * k + 4), by rw [hM]; ring⟩, ?_, hEm⟩
  · by_cases hN : (p : ℤ) ∣ a ^ 2 - a * b + b ^ 2
    · left; rw [hzero _ hN, zero_pow (by omega)]
    · right; exact hferm' _ hN
  · have hL : ρ ((A : 𝓞 K) + B * η) = (B : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) * ρ (η - 1) := by
      have : (A : 𝓞 K) + B * η = ((A + B : ℤ) : 𝓞 K) + B * (η - 1) := by push_cast; ring
      rw [this, map_add, map_mul, map_intCast, map_intCast, hzero _ hpM, zero_add]
    have hR : ρ (u * (η - 1) ^ e * ((a : 𝓞 K) + b * η) ^ 3) ^ M =
        ρ u ^ M * E ^ e * (((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) ^
          (18 * k + 4) := by
      rw [map_mul, map_mul, map_pow, map_pow, mul_pow, mul_pow, ← pow_mul (ρ (η - 1)) e,
        ← pow_mul (ρ ((a : 𝓞 K) + b * η)) 3, mul_comm e M, pow_mul (ρ (η - 1)) M e, hlam, hnorm]
    have hc : ρ ((A : 𝓞 K) + B * η) ^ M = ρ (u * (η - 1) ^ e * ((a : 𝓞 K) + b * η) ^ 3) ^ M := by
      rw [h]
    rw [hL, mul_pow, hB, one_mul, hlam, hR] at hc
    exact hc

/-! ### The unit in the cube factorization -/

/-- Without a factor `η − 1` the unit is `± η²`. -/
lemma unit_e0 (hp : p.Prime) (hp18 : p % 18 = 5) {A B : ℤ} (hpM : (p : ℤ) ∣ A + B)
    (hpB : ¬ (p : ℤ) ∣ B) (u : (𝓞 K)ˣ) (γ : 𝓞 K) (h : (A : 𝓞 K) + B * η = γ ^ 3 * u) :
    (u : 𝓞 K) = η ^ 2 ∨ (u : 𝓞 K) = -η ^ 2 := by
  have : Nontrivial (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) := quot_nontrivial hζ (by omega)
  obtain ⟨m, c, hc, hm, hE, hEm⟩ := char_eq hζ hp hp18 hpM hpB (u : 𝓞 K) γ 0 (by rw [h]; ring)
  set ρ := Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)})
  have hE3 : ρ η ^ 3 = 1 := by rw [← map_pow, eta_cube hζ, map_one]
  have hne : ρ η ≠ 1 := eta_ne_one hζ (by omega)
  rcases hc with rfl | rfl
  · exfalso
    rw [mul_zero] at hE
    rw [hE] at hE3
    simp at hE3
  rw [pow_zero, mul_one, mul_one] at hE
  have hu := Units.mem hζ u
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simpa using hE) hne
  · exact absurd (by simpa [hm.neg_one_pow] using hE) hne
  · exfalso; apply hne
    simp only [IsUnit.unit_spec] at hE
    rw [hEm] at hE
    linear_combination (1 + ρ η) * hE + hE3
  · exfalso; apply hne
    simp only [Units.val_neg, IsUnit.unit_spec, map_neg, hm.neg_pow] at hE
    rw [hEm] at hE
    linear_combination (1 + ρ η) * hE + hE3
  · left; simp
  · right; simp

/-- With one factor `η − 1` the unit is `± 1`. -/
lemma unit_e1 (hp : p.Prime) (hp18 : p % 18 = 5) {A B : ℤ} (hpM : (p : ℤ) ∣ A + B)
    (hpB : ¬ (p : ℤ) ∣ B) (u : (𝓞 K)ˣ) (γ : 𝓞 K)
    (h : (A : 𝓞 K) + B * η = (η - 1) * (γ ^ 3 * u)) :
    (u : 𝓞 K) = 1 ∨ (u : 𝓞 K) = -1 := by
  have : Nontrivial (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) := quot_nontrivial hζ (by omega)
  obtain ⟨m, c, hc, hm, hE, hEm⟩ := char_eq hζ hp hp18 hpM hpB (u : 𝓞 K) γ 1 (by rw [h]; ring)
  set ρ := Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)})
  have hE3 : ρ η ^ 3 = 1 := by rw [← map_pow, eta_cube hζ, map_one]
  have hne : ρ η ≠ 1 := eta_ne_one hζ (by omega)
  rcases hc with rfl | rfl
  · exfalso
    rw [mul_zero] at hE
    rw [hE] at hE3
    simp at hE3
  rw [pow_one, mul_one] at hE
  have hχ : ρ u ^ m = 1 := by
    linear_combination (-(ρ η) ^ 2) * hE + (1 - ρ u ^ m) * hE3
  have hu := Units.mem hζ u
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · left; simp
  · right; simp
  · exfalso; apply hne
    simp only [IsUnit.unit_spec] at hχ
    rw [hEm] at hχ
    linear_combination (-(ρ η)) * hχ + hE3
  · exfalso; apply hne
    simp only [Units.val_neg, IsUnit.unit_spec, map_neg, hm.neg_pow] at hχ
    rw [hEm] at hχ
    linear_combination (-(ρ η)) * hχ + hE3
  · exfalso; apply hne
    simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow] at hχ
    rw [← pow_mul, mul_comm, pow_mul, hEm] at hχ
    linear_combination hχ - (ρ η) * hE3
  · exfalso; apply hne
    simp only [Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_neg, map_pow,
      hm.neg_pow] at hχ
    rw [← pow_mul, mul_comm, pow_mul, hEm] at hχ
    linear_combination hχ - (ρ η) * hE3

/-! ### The two cases of the descent -/

include hζ in
/-- **Case `3 ∤ C`.** Then `A ≡ B (mod 3)`. -/
theorem e0_K (hp : p.Prime) (hp18 : p % 18 = 5) {A B n : ℤ} (hAB : IsCoprime A B)
    (hpM : (p : ℤ) ∣ A + B) (hpB : ¬ (p : ℤ) ∣ B) (hN : A ^ 2 - A * B + B ^ 2 = n ^ 3)
    (h3 : ¬ (3 : ℤ) ∣ A ^ 2 - A * B + B ^ 2) : (3 : ℤ) ∣ A - B := by
  have := IsCyclotomicExtension.Rat.three_pid K
  obtain ⟨s, t, hst⟩ := hAB
  obtain ⟨a, b, hab⟩ := (Prime.coprime_iff_not_dvd Int.prime_three).mpr h3
  have hst' : (s : 𝓞 K) * A + t * B = 1 := by exact_mod_cast congrArg (Int.cast (R := 𝓞 K)) hst
  have hab' : (a : 𝓞 K) * 3 + b * ((A ^ 2 - A * B + B ^ 2 : ℤ) : 𝓞 K) = 1 := by
    exact_mod_cast congrArg (Int.cast (R := 𝓞 K)) hab
  have hNK := norm_eq hζ A B
  have h1 : η * (η - 1) = ((A : 𝓞 K) + B * η) * (s * η ^ 2 - t) +
      ((A : 𝓞 K) + B * η ^ 2) * (t - s * η) := by
    linear_combination (η - η ^ 2) * hst'
  have hcop : IsCoprime ((A : 𝓞 K) + B * η) ((A : 𝓞 K) + B * η ^ 2) := by
    refine ⟨-(a : 𝓞 K) * η * (η - 1) * (s * η ^ 2 - t),
      -(a : 𝓞 K) * η * (η - 1) * (t - s * η) + b * ((A : 𝓞 K) + B * η), ?_⟩
    linear_combination ((a : 𝓞 K) * η * (η - 1)) * h1 + (-(a : 𝓞 K)) * three_eq hζ +
      (b : 𝓞 K) * hNK + hab'
  have hprod : ((A : 𝓞 K) + B * η) * ((A : 𝓞 K) + B * η ^ 2) = (n : 𝓞 K) ^ 3 := by
    rw [hNK, hN]; push_cast; ring
  obtain ⟨γ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hunit := unit_e0 hζ hp hp18 hpM hpB u γ hu.symm
  obtain ⟨f, g, rfl⟩ := coords hζ γ
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq Nat.prime_three (f : 𝓞 K) (g * η)
  rcases hunit with hu2 | hu2
  · have hdvd : ((3 : ℤ) : 𝓞 K) ∣ ((A + (f ^ 3 + g ^ 3) : ℤ) : 𝓞 K) +
        ((B + (f ^ 3 + g ^ 3) : ℤ) : 𝓞 K) * η := by
      refine ⟨(f : 𝓞 K) * g * r, ?_⟩
      push_cast
      linear_combination (-1 : 𝓞 K) * hu + ((f : 𝓞 K) + g * η) ^ 3 * hu2 + η ^ 2 * hr +
        ((f : 𝓞 K) ^ 3 + g ^ 3) * eta_rel hζ + ((g : 𝓞 K) ^ 3 * η ^ 2 + 3 * f * g * r) *
          eta_cube hζ
    obtain ⟨d1, d2⟩ := (int_dvd_iff hζ _ _ _).mp hdvd
    have := dvd_sub d1 d2
    rwa [show A + (f ^ 3 + g ^ 3) - (B + (f ^ 3 + g ^ 3)) = A - B by ring] at this
  · have hdvd : ((3 : ℤ) : 𝓞 K) ∣ ((A - (f ^ 3 + g ^ 3) : ℤ) : 𝓞 K) +
        ((B - (f ^ 3 + g ^ 3) : ℤ) : 𝓞 K) * η := by
      refine ⟨-(f : 𝓞 K) * g * r, ?_⟩
      push_cast
      linear_combination (-1 : 𝓞 K) * hu + ((f : 𝓞 K) + g * η) ^ 3 * hu2 - η ^ 2 * hr -
        ((f : 𝓞 K) ^ 3 + g ^ 3) * eta_rel hζ - ((g : 𝓞 K) ^ 3 * η ^ 2 + 3 * f * g * r) *
          eta_cube hζ
    obtain ⟨d1, d2⟩ := (int_dvd_iff hζ _ _ _).mp hdvd
    have := dvd_sub d1 d2
    rwa [show A - (f ^ 3 + g ^ 3) - (B - (f ^ 3 + g ^ 3)) = A - B by ring] at this

include hζ in
/-- **Case `3 ∣ C`.** Then `A + B η = (η − 1)(f + g η)³`, i.e. `A`, `B` are the explicit cubic
forms below. -/
theorem e1_K (hp : p.Prime) (hp18 : p % 18 = 5) {A B n m : ℤ} (hAB : IsCoprime A B)
    (hpM : (p : ℤ) ∣ A + B) (hpB : ¬ (p : ℤ) ∣ B) (hm : A + B = 3 * m)
    (hN : A ^ 2 - A * B + B ^ 2 = 3 * n ^ 3) :
    ∃ f g : ℤ, A = -f ^ 3 - g ^ 3 - 3 * f ^ 2 * g + 6 * f * g ^ 2 ∧
      B = f ^ 3 + g ^ 3 - 6 * f ^ 2 * g + 3 * f * g ^ 2 := by
  have := IsCyclotomicExtension.Rat.three_pid K
  obtain ⟨s, t, hst⟩ := hAB
  have hst' : (s : 𝓞 K) * A + t * B = 1 := by exact_mod_cast congrArg (Int.cast (R := 𝓞 K)) hst
  have hm' : (A : 𝓞 K) + B = 3 * m := by exact_mod_cast congrArg (Int.cast (R := 𝓞 K)) hm
  have h3 := three_eq hζ
  have hα : (A : 𝓞 K) + B * η = (η - 1) * (B - η ^ 2 * (η - 1) * m) := by
    linear_combination hm' + (m : 𝓞 K) * h3
  have hβ : (A : 𝓞 K) + B * η ^ 2 = (η - 1) * (B * (η + 1) - η ^ 2 * (η - 1) * m) := by
    linear_combination hm' + (m : 𝓞 K) * h3
  have hNK := norm_eq hζ A B
  have hprod0 : (η - 1) ^ 2 * ((B - η ^ 2 * (η - 1) * m) * (B * (η + 1) - η ^ 2 * (η - 1) * m)) =
      (η - 1) ^ 2 * (-η ^ 2 * (n : 𝓞 K) ^ 3) := by
    have e : (η - 1) ^ 2 * ((B - η ^ 2 * (η - 1) * m) * (B * (η + 1) - η ^ 2 * (η - 1) * m)) =
        ((A : 𝓞 K) + B * η) * (A + B * η ^ 2) := by rw [hα, hβ]; ring
    rw [e, hNK, hN]; push_cast; rw [h3]; ring
  have hprod1 := mul_left_cancel₀ (pow_ne_zero 2 (lam_ne_zero hζ)) hprod0
  have hprod : (B - η ^ 2 * (η - 1) * m) * ((B * (η + 1) - η ^ 2 * (η - 1) * m) * (-η)) =
      (n : 𝓞 K) ^ 3 := by
    linear_combination (-η) * hprod1 + ((n : 𝓞 K) ^ 3) * eta_cube hζ
  have k2 : η ^ 2 * (B - η ^ 2 * (η - 1) * m) - η * (B * (η + 1) - η ^ 2 * (η - 1) * m) =
      A * η := by
    linear_combination (-η) * hm' + (-(m : 𝓞 K) * η) * h3
  have hcop : IsCoprime (B - η ^ 2 * (η - 1) * (m : 𝓞 K))
      ((B * (η + 1) - η ^ 2 * (η - 1) * m) * (-η)) := by
    refine ⟨η ^ 2 * (s * η ^ 2 - t), -η * (t - s * η), ?_⟩
    linear_combination (s * η ^ 2 : 𝓞 K) * k2 + ((s : 𝓞 K) * A + t * B) * eta_cube hζ + hst'
  obtain ⟨γ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hunit := unit_e1 hζ hp hp18 hpM hpB u γ (by rw [hα, ← hu])
  obtain ⟨δ, hδ⟩ : ∃ δ : 𝓞 K, (A : 𝓞 K) + B * η = (η - 1) * δ ^ 3 := by
    rcases hunit with h1 | h1
    · exact ⟨γ, by rw [hα, ← hu, h1]; ring⟩
    · exact ⟨-γ, by rw [hα, ← hu, h1]; ring⟩
  obtain ⟨f, g, rfl⟩ := coords hζ δ
  refine ⟨f, g, ?_⟩
  have h0 : ((A - (-f ^ 3 - g ^ 3 - 3 * f ^ 2 * g + 6 * f * g ^ 2) : ℤ) : 𝓞 K) +
      ((B - (f ^ 3 + g ^ 3 - 6 * f ^ 2 * g + 3 * f * g ^ 2) : ℤ) : 𝓞 K) * η = 0 := by
    push_cast
    linear_combination hδ + ((g : 𝓞 K) ^ 3 * η ^ 2 + (3 * f * g ^ 2 - 2 * g ^ 3) * η +
      (3 * f ^ 2 * g - 6 * f * g ^ 2 + g ^ 3)) * eta_rel hζ
  obtain ⟨hA, hB⟩ := coords_unique hζ h0
  exact ⟨by linarith, by linarith⟩

end Eisenstein

set_option backward.isDefEq.respectTransparency false in
/-- `e0_K` over `ℚ(ζ₃)`. -/
theorem e0 {p : ℕ} (hp : p.Prime) (hp18 : p % 18 = 5) {A B n : ℤ} (hAB : IsCoprime A B)
    (hpM : (p : ℤ) ∣ A + B) (hpB : ¬ (p : ℤ) ∣ B) (hN : A ^ 2 - A * B + B ^ 2 = n ^ 3)
    (h3 : ¬ (3 : ℤ) ∣ A ^ 2 - A * B + B ^ 2) : (3 : ℤ) ∣ A - B := by
  have : NumberField (CyclotomicField 3 ℚ) := IsCyclotomicExtension.numberField {3} ℚ _
  exact e0_K (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hp hp18 hAB hpM hpB hN h3

set_option backward.isDefEq.respectTransparency false in
/-- `e1_K` over `ℚ(ζ₃)`. -/
theorem e1 {p : ℕ} (hp : p.Prime) (hp18 : p % 18 = 5) {A B n m : ℤ} (hAB : IsCoprime A B)
    (hpM : (p : ℤ) ∣ A + B) (hpB : ¬ (p : ℤ) ∣ B) (hm : A + B = 3 * m)
    (hN : A ^ 2 - A * B + B ^ 2 = 3 * n ^ 3) :
    ∃ f g : ℤ, A = -f ^ 3 - g ^ 3 - 3 * f ^ 2 * g + 6 * f * g ^ 2 ∧
      B = f ^ 3 + g ^ 3 - 6 * f ^ 2 * g + 3 * f * g ^ 2 := by
  have : NumberField (CyclotomicField 3 ℚ) := IsCyclotomicExtension.numberField {3} ℚ _
  exact e1_K (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hp hp18 hAB hpM hpB hm hN

/-! ## The integer descent -/

section Descent

/-- A factor of a coprime factorization of `p q W³` is a cube times the primes it contains. -/
lemma factor_form {p q T S W : ℤ} (hp : Prime p) (hq : Prime q) (hpq : IsCoprime p q)
    (h : T * S = p * q * W ^ 3) (hTS : IsCoprime T S) :
    ∃ t, T = (if p ∣ T then p else 1) * (if q ∣ T then q else 1) * t ^ 3 := by
  have hp0 := hp.ne_zero
  have hq0 := hq.ne_zero
  by_cases hpT : p ∣ T <;> by_cases hqT : q ∣ T <;> simp only [hpT, hqT, ↓reduceIte]
  · exact cube_part (D := p * q) (E := 1) (W := W) (by rw [h]; ring) hTS (hpq.mul_dvd hpT hqT)
      isCoprime_one_left (mul_ne_zero hp0 hq0) one_ne_zero
  · obtain ⟨t, ht⟩ := cube_part (D := p) (E := q) (W := W) h hTS hpT
      ((Prime.coprime_iff_not_dvd hq).mpr hqT) hp0 hq0
    exact ⟨t, by rw [ht]; ring⟩
  · obtain ⟨t, ht⟩ := cube_part (D := q) (E := p) (W := W) (by rw [h]; ring) hTS hqT
      ((Prime.coprime_iff_not_dvd hp).mpr hpT) hq0 hp0
    exact ⟨t, by rw [ht]; ring⟩
  · obtain ⟨t, ht⟩ := cube_part (D := 1) (E := p * q) (W := W) (by rw [h]; ring) hTS (one_dvd _)
      (IsCoprime.mul_left ((Prime.coprime_iff_not_dvd hp).mpr hpT)
        ((Prime.coprime_iff_not_dvd hq).mpr hqT)) one_ne_zero (mul_ne_zero hp0 hq0)
    exact ⟨t, by rw [ht]; ring⟩

/-- `p` and `q` in different factors: impossible modulo 9. -/
lemma mod9_case {X Y Z x y z a b c : ℤ} (hXY : IsCoprime X Y) (hXZ : IsCoprime X Z)
    (hYZ : IsCoprime Y Z) (hx : X = a * x ^ 3) (hy : Y = b * y ^ 3) (hz : Z = c * z ^ 3)
    (hsum : X = Y + Z)
    (habc : ((a : ZMod 9) = 5 ∧ (b : ZMod 9) = 2 ∧ (c : ZMod 9) = 1) ∨
      ((a : ZMod 9) = 5 ∧ (b : ZMod 9) = 1 ∧ (c : ZMod 9) = 2) ∨
      ((a : ZMod 9) = 2 ∧ (b : ZMod 9) = 5 ∧ (c : ZMod 9) = 1) ∨
      ((a : ZMod 9) = 2 ∧ (b : ZMod 9) = 1 ∧ (c : ZMod 9) = 5) ∨
      ((a : ZMod 9) = 1 ∧ (b : ZMod 9) = 5 ∧ (c : ZMod 9) = 2) ∨
      ((a : ZMod 9) = 1 ∧ (b : ZMod 9) = 2 ∧ (c : ZMod 9) = 5)) : False := by
  have h3 : ∀ T t d : ℤ, T = d * t ^ 3 → (3 : ℤ) ∣ t → (3 : ℤ) ∣ T := by
    intro T t d hT ht; rw [hT]; exact (dvd_pow ht (by norm_num)).mul_left d
  have n3 : ∀ U V : ℤ, IsCoprime U V → (3 : ℤ) ∣ U → (3 : ℤ) ∣ V → False :=
    fun U V h hU hV => Int.prime_three.not_isUnit (h.isUnit_of_dvd' hU hV)
  have cxy : (3 : ZMod 9) * x ≠ 0 ∨ (3 : ZMod 9) * y ≠ 0 := by
    by_contra hc; simp only [not_or, ne_eq, not_not] at hc
    exact n3 X Y hXY (h3 X x a hx ((three_dvd_iff x).mpr hc.1))
      (h3 Y y b hy ((three_dvd_iff y).mpr hc.2))
  have cxz : (3 : ZMod 9) * x ≠ 0 ∨ (3 : ZMod 9) * z ≠ 0 := by
    by_contra hc; simp only [not_or, ne_eq, not_not] at hc
    exact n3 X Z hXZ (h3 X x a hx ((three_dvd_iff x).mpr hc.1))
      (h3 Z z c hz ((three_dvd_iff z).mpr hc.2))
  have cyz : (3 : ZMod 9) * y ≠ 0 ∨ (3 : ZMod 9) * z ≠ 0 := by
    by_contra hc; simp only [not_or, ne_eq, not_not] at hc
    exact n3 Y Z hYZ (h3 Y y b hy ((three_dvd_iff y).mpr hc.1))
      (h3 Z z c hz ((three_dvd_iff z).mpr hc.2))
  have heq : (a : ZMod 9) * (x : ZMod 9) ^ 3 =
      (b : ZMod 9) * (y : ZMod 9) ^ 3 + (c : ZMod 9) * (z : ZMod 9) ^ 3 := by
    have := congrArg (Int.cast : ℤ → ZMod 9)
      (show a * x ^ 3 = b * y ^ 3 + c * z ^ 3 by rw [← hx, ← hy, ← hz, hsum])
    push_cast at this
    exact this
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mod9_split _ _ _ cxy cxz cyz
  rcases habc with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
    ⟨ha, hb, hc⟩ <;> rw [ha, hb, hc] at heq
  · exact m1 heq
  · exact m2 heq
  · exact m3 heq
  · exact m4 heq
  · exact m5 heq
  · exact m6 heq

lemma natAbs_le_of_cube {x y z W : ℤ} (h : (x * y * z) ^ 3 = W ^ 3) (hy : y ≠ 0) (hz : z ≠ 0) :
    x.natAbs ≤ W.natAbs := by
  have hW : x * y * z = W := (Odd.strictMono_pow (⟨1, rfl⟩ : Odd 3)).injective h
  rw [← hW, Int.natAbs_mul, Int.natAbs_mul]
  have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy
  have hz1 : 1 ≤ z.natAbs := Int.natAbs_pos.mpr hz
  calc x.natAbs = x.natAbs * 1 * 1 := by ring
    _ ≤ x.natAbs * y.natAbs * z.natAbs := by gcongr

/-- **Integer descent.** Pairwise coprime nonzero `X = Y + Z` with `X Y Z = p q W³` give a
solution of `a³ + b³ = p q c³` with `0 < |c| ≤ |W|`. -/
lemma split_descent {p q X Y Z W : ℤ} (hp : Prime p) (hq : Prime q) (hpq : IsCoprime p q)
    (hp9 : (p : ZMod 9) = 5) (hq9 : (q : ZMod 9) = 2)
    (hsum : X = Y + Z) (hXY : IsCoprime X Y) (hXZ : IsCoprime X Z) (hYZ : IsCoprime Y Z)
    (hX0 : X ≠ 0) (hY0 : Y ≠ 0) (hZ0 : Z ≠ 0) (h : X * Y * Z = p * q * W ^ 3) :
    ∃ a b c : ℤ, a ^ 3 + b ^ 3 = p * q * c ^ 3 ∧ c ≠ 0 ∧ c.natAbs ≤ W.natAbs := by
  obtain ⟨x, hx⟩ := factor_form hp hq hpq (T := X) (S := Y * Z) (W := W) (by rw [← h]; ring)
    (hXY.mul_right hXZ)
  obtain ⟨y, hy⟩ := factor_form hp hq hpq (T := Y) (S := X * Z) (W := W) (by rw [← h]; ring)
    (hXY.symm.mul_right hYZ)
  obtain ⟨z, hz⟩ := factor_form hp hq hpq (T := Z) (S := X * Y) (W := W) (by rw [← h]; ring)
    (hXZ.symm.mul_right hYZ.symm)
  have hd0 : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have loc : ∀ r : ℤ, Prime r → r ∣ p * q → (r ∣ X ∧ ¬ r ∣ Y ∧ ¬ r ∣ Z) ∨
      (¬ r ∣ X ∧ r ∣ Y ∧ ¬ r ∣ Z) ∨ (¬ r ∣ X ∧ ¬ r ∣ Y ∧ r ∣ Z) := by
    intro r hr hrd
    have hrXYZ : r ∣ X * Y * Z := h ▸ hrd.mul_right _
    have nXY : r ∣ X → r ∣ Y → False := fun a b => hr.not_isUnit (hXY.isUnit_of_dvd' a b)
    have nXZ : r ∣ X → r ∣ Z → False := fun a b => hr.not_isUnit (hXZ.isUnit_of_dvd' a b)
    have nYZ : r ∣ Y → r ∣ Z → False := fun a b => hr.not_isUnit (hYZ.isUnit_of_dvd' a b)
    rcases hr.dvd_or_dvd hrXYZ with hXY' | hZ
    · rcases hr.dvd_or_dvd hXY' with hX | hY
      · exact Or.inl ⟨hX, nXY hX, nXZ hX⟩
      · exact Or.inr (Or.inl ⟨fun hX => nXY hX hY, hY, nYZ hY⟩)
    · exact Or.inr (Or.inr ⟨fun hX => nXZ hX hZ, fun hY => nYZ hY hZ, hZ⟩)
  have nz : ∀ T t d : ℤ, T ≠ 0 → T = d * t ^ 3 → t ≠ 0 := by
    rintro T t d hT hTt rfl; exact hT (by rw [hTt]; ring)
  have h1 : (1 : ZMod 9) = ((1 : ℤ) : ZMod 9) := by simp
  rcases loc p hp (dvd_mul_right p q) with ⟨hpX, hpY, hpZ⟩ | ⟨hpX, hpY, hpZ⟩ | ⟨hpX, hpY, hpZ⟩ <;>
  rcases loc q hq (dvd_mul_left q p) with ⟨hqX, hqY, hqZ⟩ | ⟨hqX, hqY, hqZ⟩ | ⟨hqX, hqY, hqZ⟩ <;>
  simp only [hpX, hpY, hpZ, hqX, hqY, hqZ, ↓reduceIte, one_mul, mul_one] at hx hy hz
  · -- `p q` divides `X`
    refine ⟨y, z, x, by linear_combination hx - hsum - hy - hz, nz X x _ hX0 hx, ?_⟩
    have : p * q * (x * y * z) ^ 3 = p * q * W ^ 3 := by rw [← h, hx, hy, hz]; ring
    exact natAbs_le_of_cube (mul_left_cancel₀ hd0 this) (nz Y y 1 hY0 (by rw [hy]; ring))
      (nz Z z 1 hZ0 (by rw [hz]; ring))
  · exact (mod9_case (a := p) (b := q) (c := 1) hXY hXZ hYZ hx hy (by rw [hz]; ring) hsum
      (Or.inl ⟨hp9, hq9, h1⟩)).elim
  · exact (mod9_case (a := p) (b := 1) (c := q) hXY hXZ hYZ hx (by rw [hy]; ring) hz hsum
      (Or.inr (Or.inl ⟨hp9, h1, hq9⟩))).elim
  · exact (mod9_case (a := q) (b := p) (c := 1) hXY hXZ hYZ hx hy (by rw [hz]; ring) hsum
      (Or.inr (Or.inr (Or.inl ⟨hq9, hp9, h1⟩)))).elim
  · -- `p q` divides `Y`
    refine ⟨x, -z, y, by linear_combination hsum - hx + hy + hz, nz Y y _ hY0 hy, ?_⟩
    have : p * q * (y * x * z) ^ 3 = p * q * W ^ 3 := by rw [← h, hx, hy, hz]; ring
    exact natAbs_le_of_cube (mul_left_cancel₀ hd0 this) (nz X x 1 hX0 (by rw [hx]; ring))
      (nz Z z 1 hZ0 (by rw [hz]; ring))
  · exact (mod9_case (a := 1) (b := p) (c := q) hXY hXZ hYZ (by rw [hx]; ring) hy hz hsum
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hp9, hq9⟩)))))).elim
  · exact (mod9_case (a := q) (b := 1) (c := p) hXY hXZ hYZ hx (by rw [hy]; ring) hz hsum
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq9, h1, hp9⟩))))).elim
  · exact (mod9_case (a := 1) (b := q) (c := p) hXY hXZ hYZ (by rw [hx]; ring) hy hz hsum
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, hq9, hp9⟩)))))).elim
  · -- `p q` divides `Z`
    refine ⟨x, -y, z, by linear_combination hsum - hx + hy + hz, nz Z z _ hZ0 hz, ?_⟩
    have : p * q * (z * x * y) ^ 3 = p * q * W ^ 3 := by rw [← h, hx, hy, hz]; ring
    exact natAbs_le_of_cube (mul_left_cancel₀ hd0 this) (nz X x 1 hX0 (by rw [hx]; ring))
      (nz Y y 1 hY0 (by rw [hy]; ring))

/-- The descent after the parametrization: `A + B = −9 f g (f − g)`,
`A² − AB + B² = 3 (f² − fg + g²)³`, and the three factors `f, g, f − g` give a smaller solution. -/
lemma descent_fg {p q A B C₁ f g : ℤ} (hpz : Prime p) (hqz : Prime q) (hpq : IsCoprime p q)
    (hsq : Squarefree (p * q)) (hd0 : p * q ≠ 0) (hp9 : (p : ZMod 9) = 5)
    (hq9 : (q : ZMod 9) = 2) (hcop : IsCoprime A B)
    (hA : A = -f ^ 3 - g ^ 3 - 3 * f ^ 2 * g + 6 * f * g ^ 2)
    (hB : B = f ^ 3 + g ^ 3 - 6 * f ^ 2 * g + 3 * f * g ^ 2)
    (h : A ^ 3 + B ^ 3 = p * q * (3 * C₁) ^ 3) (hC : 3 * C₁ ≠ 0) :
    ∃ a b c : ℤ, a ^ 3 + b ^ 3 = p * q * c ^ 3 ∧ c ≠ 0 ∧ c.natAbs < (3 * C₁).natAbs := by
  have hkey : -27 * (f * g * (f - g)) * (f ^ 2 - f * g + g ^ 2) ^ 3 = p * q * (3 * C₁) ^ 3 := by
    rw [← h, hA, hB]; ring
  have hfg0 : f * g * (f - g) ≠ 0 := by
    intro h0
    rw [h0] at hkey
    apply hC
    have : p * q * (3 * C₁) ^ 3 = 0 := by rw [← hkey]; ring
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left hd0)
  have hf0 : f ≠ 0 := fun h0 => hfg0 (by rw [h0]; ring)
  have hg0 : g ≠ 0 := fun h0 => hfg0 (by rw [h0]; ring)
  have hfg0' : f - g ≠ 0 := fun h0 => hfg0 (by rw [h0]; ring)
  obtain ⟨U, hU⟩ : ∃ U, U = f ^ 2 - f * g + g ^ 2 := ⟨_, rfl⟩
  rw [← hU] at hkey
  have hU0 : U ≠ 0 := by
    intro h0
    have h4 : (2 * f - g) ^ 2 + 3 * g ^ 2 = 0 := by linear_combination 4 * (hU.symm.trans h0)
    have : g ^ 2 = 0 := by nlinarith [sq_nonneg (2 * f - g), sq_nonneg g]
    exact hg0 (pow_eq_zero_iff (by norm_num) |>.mp this)
  obtain ⟨C', hC'⟩ : 3 * U ∣ 3 * C₁ :=
    dvd_of_cube_dvd hsq ⟨-(f * g * (f - g)), by linear_combination -hkey⟩
  have hfgC : f * g * (f - g) = p * q * (-C') ^ 3 := by
    have h27 : (27 * U ^ 3) * (f * g * (f - g)) = (27 * U ^ 3) * (p * q * (-C') ^ 3) := by
      rw [hC'] at hkey; linear_combination -hkey
    exact mul_left_cancel₀ (by positivity) h27
  have hfg : IsCoprime f g := by
    apply isCoprime_of_primes
    intro ℓ hℓ hf hg
    obtain ⟨f', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hg
    have hℓA : (ℓ : ℤ) ∣ A := ⟨ℓ ^ 2 * (-f' ^ 3 - g' ^ 3 - 3 * f' ^ 2 * g' + 6 * f' * g' ^ 2),
      by rw [hA]; ring⟩
    have hℓB : (ℓ : ℤ) ∣ B := ⟨ℓ ^ 2 * (f' ^ 3 + g' ^ 3 - 6 * f' ^ 2 * g' + 3 * f' * g' ^ 2),
      by rw [hB]; ring⟩
    exact (Nat.prime_iff_prime_int.mp hℓ).not_isUnit (hcop.isUnit_of_dvd' hℓA hℓB)
  obtain ⟨u, v, huv⟩ := hfg
  have hfZ : IsCoprime f (f - g) := ⟨u + v, -v, by linear_combination huv⟩
  have hgZ : IsCoprime g (f - g) := ⟨u + v, u, by linear_combination huv⟩
  obtain ⟨a', b', c', hsol, hc'0, hc'le⟩ := split_descent hpz hqz hpq hp9 hq9
    (show f = g + (f - g) by ring) ⟨u, v, huv⟩ hfZ hgZ hf0 hg0 hfg0' hfgC
  have hC'0 : C' ≠ 0 := by rintro rfl; apply hC; rw [hC']; ring
  refine ⟨a', b', c', hsol, hc'0, ?_⟩
  have e1 : (3 * C₁).natAbs = 3 * U.natAbs * C'.natAbs := by
    rw [hC', Int.natAbs_mul, Int.natAbs_mul]; rfl
  rw [e1]
  have hU1 : 1 ≤ U.natAbs := Int.natAbs_pos.mpr hU0
  have hC1 : 1 ≤ C'.natAbs := Int.natAbs_pos.mpr hC'0
  have hle : c'.natAbs ≤ C'.natAbs := by simpa using hc'le
  have h3 : 3 * 1 * C'.natAbs ≤ 3 * U.natAbs * C'.natAbs :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hU1)
  omega

end Descent

/-! ## The main theorem -/

section Main

variable {p q : ℕ}

/-- Consequences of the hypotheses on `p` and `q`. -/
lemma pq_facts (hp : p.Prime) (hq : q.Prime) (hp9 : p % 9 = 5) (hq9 : q % 9 = 2) :
    p % 18 = 5 ∧ Prime (p : ℤ) ∧ Prime (q : ℤ) ∧ IsCoprime (p : ℤ) q ∧
      Squarefree ((p : ℤ) * q) ∧ (p : ℤ) * q ≠ 0 ∧ ((p : ℤ) : ZMod 9) = 5 ∧
      ((q : ℤ) : ZMod 9) = 2 := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hcopN : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  refine ⟨by omega, hpz, hqz, Nat.isCoprime_iff_coprime.mpr hcopN, ?_,
    mul_ne_zero hpz.ne_zero hqz.ne_zero, ?_, ?_⟩
  · rw [show ((p : ℤ) * q) = ((p * q : ℕ) : ℤ) by push_cast; ring, Int.squarefree_natCast,
      Nat.squarefree_mul_iff]
    exact ⟨hcopN, hp.prime.squarefree, hq.prime.squarefree⟩
  · rw [Int.cast_natCast, ← ZMod.natCast_mod, hp9]; rfl
  · rw [Int.cast_natCast, ← ZMod.natCast_mod, hq9]; rfl

/-- At a prime `r ≡ 2 (mod 3)` dividing `p q`, a coprime solution has `r ∣ A + B`, `r ∤ B`. -/
lemma inert_sum {r : ℕ} (hr : r.Prime) (hr3 : r % 3 = 2)
    (hrd : (r : ℤ) ∣ (p : ℤ) * q) {A B C : ℤ} (hcop : IsCoprime A B)
    (h : A ^ 3 + B ^ 3 = (p : ℤ) * q * C ^ 3) : (r : ℤ) ∣ A + B ∧ ¬ (r : ℤ) ∣ B := by
  have hrz : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hrS : (r : ℤ) ∣ A ^ 3 + B ^ 3 := by rw [h]; exact (hrd.mul_right _)
  have hrB : ¬ (r : ℤ) ∣ B := by
    intro hrB
    have : (r : ℤ) ∣ A ^ 3 := (dvd_add_left (dvd_pow hrB (by norm_num))).mp hrS
    exact hrz.not_isUnit (hcop.isUnit_of_dvd' (hrz.dvd_of_dvd_pow this) hrB)
  refine ⟨?_, hrB⟩
  have := root_congr hr hr3 (u := A) (v := -B) (by rwa [dvd_neg])
    (by rw [show A ^ 3 - (-B) ^ 3 = A ^ 3 + B ^ 3 by ring]; exact hrS)
  simpa using this

/-- A prime dividing both `A + B` and `A² − AB + B²`, for coprime `A, B`, is `3`. -/
lemma common_prime {A B : ℤ} (hcop : IsCoprime A B) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓS : (ℓ : ℤ) ∣ A + B) (hℓN : (ℓ : ℤ) ∣ A ^ 2 - A * B + B ^ 2) : ℓ = 3 := by
  have hℓz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have h3AB : (ℓ : ℤ) ∣ 3 * (A * B) := by
    have e : 3 * (A * B) = (A + B) ^ 2 - (A ^ 2 - A * B + B ^ 2) := by ring
    rw [e]; exact dvd_sub (dvd_pow hℓS two_ne_zero) hℓN
  rcases hℓz.dvd_or_dvd h3AB with h3 | hAB
  · exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp (by exact_mod_cast h3)
  · exfalso
    rcases hℓz.dvd_or_dvd hAB with hA | hB
    · exact hℓz.not_isUnit (hcop.isUnit_of_dvd' hA (by simpa using dvd_sub hℓS hA))
    · exact hℓz.not_isUnit (hcop.isUnit_of_dvd' (by simpa using dvd_sub hℓS hB) hB)

/-- **Case `3 ∤ C`** is impossible for a coprime solution. -/
lemma case_not_three (hp : p.Prime) (hq : q.Prime) (hp9 : p % 9 = 5) (hq9 : q % 9 = 2)
    {A B C : ℤ} (hcop : IsCoprime A B) (h : A ^ 3 + B ^ 3 = (p : ℤ) * q * C ^ 3)
    (h3C : ¬ (3 : ℤ) ∣ C) : False := by
  obtain ⟨hp18, -, -, hpq, -, hd0, hp9', hq9'⟩ := pq_facts hp hq hp9 hq9
  obtain ⟨hpM, hpB⟩ := inert_sum hp (by omega) (dvd_mul_right _ _) hcop h
  obtain ⟨hqM, -⟩ := inert_sum hq (by omega) (dvd_mul_left _ _) hcop h
  obtain ⟨M₁, hM₁⟩ := hpq.mul_dvd hpM hqM
  have hMN : M₁ * (A ^ 2 - A * B + B ^ 2) = C ^ 3 := by
    have : (p : ℤ) * q * (M₁ * (A ^ 2 - A * B + B ^ 2)) = (p : ℤ) * q * C ^ 3 := by
      rw [← h, ← mul_assoc, ← hM₁]; ring
    exact mul_left_cancel₀ hd0 this
  have hM₁S : M₁ ∣ A + B := ⟨(p : ℤ) * q, by rw [hM₁]; ring⟩
  have h3N : ¬ (3 : ℤ) ∣ A ^ 2 - A * B + B ^ 2 := fun h3 =>
    h3C (Int.prime_three.dvd_of_dvd_pow (n := 3) (hMN ▸ h3.mul_left M₁))
  have hcopMN : IsCoprime (A ^ 2 - A * B + B ^ 2) M₁ := by
    apply isCoprime_of_primes
    intro ℓ hℓ hℓN hℓM
    have := common_prime hcop hℓ (hℓM.trans hM₁S) hℓN
    subst this
    exact h3N (by exact_mod_cast hℓN)
  obtain ⟨n₀, hn₀⟩ := exists_associated_pow_of_mul_eq_pow' hcopMN (by rw [mul_comm]; exact hMN)
  obtain ⟨n', hn'⟩ : ∃ n', A ^ 2 - A * B + B ^ 2 = n' ^ 3 := by
    rcases Int.associated_iff.mp hn₀ with h1 | h1
    · exact ⟨n₀, h1.symm⟩
    · exact ⟨-n₀, by rw [show A ^ 2 - A * B + B ^ 2 = -n₀ ^ 3 by linarith]; ring⟩
  have h3AB := e0 hp hp18 hcop hpM hpB hn' h3N
  have h3A : ¬ (3 : ℤ) ∣ A := fun h3A =>
    Int.prime_three.not_isUnit (hcop.isUnit_of_dvd' h3A (by simpa using dvd_sub h3A h3AB))
  have hcast := congrArg (Int.cast : ℤ → ZMod 9) h
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, hp9', hq9'] at hcast
  have hd9 : (5 : ZMod 9) * 2 = 1 := by decide
  rw [hd9, one_mul] at hcast
  push_cast at hcast
  have ha := (three_dvd_iff (A - B)).mp h3AB
  push_cast at ha
  exact mod9_unit _ _ _ ha (fun h0 => h3A ((three_dvd_iff A).mpr h0))
    (fun h0 => h3C ((three_dvd_iff C).mpr h0)) hcast

/-- **Case `3 ∣ C`**: a coprime solution yields a smaller one. -/
lemma case_three (hp : p.Prime) (hq : q.Prime) (hp9 : p % 9 = 5) (hq9 : q % 9 = 2)
    {A B C₁ : ℤ} (hcop : IsCoprime A B) (h : A ^ 3 + B ^ 3 = (p : ℤ) * q * (3 * C₁) ^ 3)
    (hC : 3 * C₁ ≠ 0) :
    ∃ a b c : ℤ, a ^ 3 + b ^ 3 = (p : ℤ) * q * c ^ 3 ∧ c ≠ 0 ∧ c.natAbs < (3 * C₁).natAbs := by
  obtain ⟨hp18, hpz, hqz, hpq, hsq, hd0, hp9', hq9'⟩ := pq_facts hp hq hp9 hq9
  obtain ⟨hpM, hpB⟩ := inert_sum hp (by omega) (dvd_mul_right _ _) hcop h
  obtain ⟨hqM, -⟩ := inert_sum hq (by omega) (dvd_mul_left _ _) hcop h
  obtain ⟨M₁, hM₁⟩ := hpq.mul_dvd hpM hqM
  have hMN : M₁ * (A ^ 2 - A * B + B ^ 2) = (3 * C₁) ^ 3 := by
    have : (p : ℤ) * q * (M₁ * (A ^ 2 - A * B + B ^ 2)) = (p : ℤ) * q * (3 * C₁) ^ 3 := by
      rw [← h, ← mul_assoc, ← hM₁]; ring
    exact mul_left_cancel₀ hd0 this
  have hM₁S : M₁ ∣ A + B := ⟨(p : ℤ) * q, by rw [hM₁]; ring⟩
  have h3S : (3 : ℤ) ∣ A + B := by
    have := root_congr_three (u := A) (v := -B)
      (by rw [show A ^ 3 - (-B) ^ 3 = A ^ 3 + B ^ 3 by ring, h]
          exact ⟨(p : ℤ) * q * 9 * C₁ ^ 3, by ring⟩)
    simpa using this
  have h3A : ¬ (3 : ℤ) ∣ A := fun h3A =>
    Int.prime_three.not_isUnit (hcop.isUnit_of_dvd' h3A (by simpa using dvd_sub h3S h3A))
  have h3B : ¬ (3 : ℤ) ∣ B := fun h3B =>
    Int.prime_three.not_isUnit (hcop.isUnit_of_dvd' (by simpa using dvd_sub h3S h3B) h3B)
  obtain ⟨m, hm⟩ := h3S
  have hN : A ^ 2 - A * B + B ^ 2 = 3 * (3 * m ^ 2 - A * B) := by
    linear_combination (A + B + 3 * m) * hm
  have h3N' : ¬ (3 : ℤ) ∣ 3 * m ^ 2 - A * B := by
    intro h3
    have : (3 : ℤ) ∣ A * B := by
      have := dvd_sub (dvd_mul_right 3 (m ^ 2)) h3
      rwa [show 3 * m ^ 2 - (3 * m ^ 2 - A * B) = A * B by ring] at this
    rcases Int.prime_three.dvd_or_dvd this with h | h
    · exact h3A h
    · exact h3B h
  have hMN' : M₁ * (3 * m ^ 2 - A * B) = 9 * C₁ ^ 3 := by
    have : 3 * (M₁ * (3 * m ^ 2 - A * B)) = 3 * (9 * C₁ ^ 3) := by
      linear_combination hMN - M₁ * hN
    exact mul_left_cancel₀ (by norm_num) this
  obtain ⟨M₂, rfl⟩ : (9 : ℤ) ∣ M₁ := by
    have hc : IsCoprime ((3 : ℤ) ^ 2) (3 * m ^ 2 - A * B) :=
      ((Prime.coprime_iff_not_dvd Int.prime_three).mpr h3N').pow_left
    exact hc.dvd_of_dvd_mul_right ⟨C₁ ^ 3, by rw [hMN']; ring⟩
  have hMN2 : (3 * m ^ 2 - A * B) * M₂ = C₁ ^ 3 := by
    have : 9 * ((3 * m ^ 2 - A * B) * M₂) = 9 * C₁ ^ 3 := by linear_combination hMN'
    exact mul_left_cancel₀ (by norm_num) this
  have hcop2 : IsCoprime (3 * m ^ 2 - A * B) M₂ := by
    apply isCoprime_of_primes
    intro ℓ hℓ hℓN hℓM
    have := common_prime hcop hℓ ((hℓM.mul_left 9).trans hM₁S) (by rw [hN]; exact hℓN.mul_left 3)
    subst this
    exact h3N' (by exact_mod_cast hℓN)
  obtain ⟨n₀, hn₀⟩ := exists_associated_pow_of_mul_eq_pow' hcop2 hMN2
  obtain ⟨n', hn'⟩ : ∃ n', A ^ 2 - A * B + B ^ 2 = 3 * n' ^ 3 := by
    rcases Int.associated_iff.mp hn₀ with h1 | h1
    · exact ⟨n₀, by rw [hN, h1]⟩
    · exact ⟨-n₀, by rw [hN, show 3 * m ^ 2 - A * B = -n₀ ^ 3 by linarith]; ring⟩
  obtain ⟨f, g, hA, hB⟩ := e1 hp hp18 hcop hpM hpB hm hn'
  exact descent_fg hpz hqz hpq hsq hd0 hp9' hq9' hcop hA hB h hC

/-- **`A³ + B³ = p q C³` forces `C = 0`** for primes `p ≡ 5`, `q ≡ 2 (mod 9)`. -/
theorem no_solution (hp : p.Prime) (hq : q.Prime) (hp9 : p % 9 = 5) (hq9 : q % 9 = 2) :
    ∀ A B C : ℤ, A ^ 3 + B ^ 3 = (p : ℤ) * q * C ^ 3 → C = 0 := by
  obtain ⟨-, -, -, -, hsq, -, -, -⟩ := pq_facts hp hq hp9 hq9
  suffices H : ∀ n : ℕ, ∀ A B C : ℤ, C.natAbs = n → A ^ 3 + B ^ 3 = (p : ℤ) * q * C ^ 3 →
      C = 0 from fun A B C h => H _ A B C rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B C hn h
  by_contra hC
  by_cases hcop : IsCoprime A B
  · by_cases h3C : (3 : ℤ) ∣ C
    · obtain ⟨C₁, rfl⟩ := h3C
      obtain ⟨a, b, c, hsol, hc0, hlt⟩ := case_three hp hq hp9 hq9 hcop h hC
      exact hc0 (ih _ (hn ▸ hlt) a b c rfl hsol)
    · exact case_not_three hp hq hp9 hq9 hcop h h3C
  · -- a common prime `ℓ` of `A, B` also divides `C`
    obtain ⟨ℓ, hℓ, hℓA, hℓB⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℤ) ∣ A ∧ (ℓ : ℤ) ∣ B := by
      rw [Int.isCoprime_iff_gcd_eq_one] at hcop
      obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hcop
      exact ⟨ℓ, hℓ, (Int.natCast_dvd_natCast.mpr hdvd).trans (Int.gcd_dvd_left A B),
        (Int.natCast_dvd_natCast.mpr hdvd).trans (Int.gcd_dvd_right A B)⟩
    have hℓz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    have hℓC : (ℓ : ℤ) ∣ C := by
      by_contra hnC
      have hc : IsCoprime ((ℓ : ℤ) ^ 3) (C ^ 3) :=
        ((Prime.coprime_iff_not_dvd hℓz).mpr hnC).pow
      have h3 : (ℓ : ℤ) ^ 3 ∣ (p : ℤ) * q * C ^ 3 := by
        rw [← h]; exact dvd_add (pow_dvd_pow_of_dvd hℓA 3) (pow_dvd_pow_of_dvd hℓB 3)
      have h4 : (ℓ : ℤ) ^ 3 ∣ (p : ℤ) * q := hc.dvd_of_dvd_mul_right h3
      exact hℓz.not_isUnit (hsq _ (dvd_trans ⟨ℓ, by ring⟩ h4))
    obtain ⟨A', rfl⟩ := hℓA
    obtain ⟨B', rfl⟩ := hℓB
    obtain ⟨C', rfl⟩ := hℓC
    have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
    have h' : A' ^ 3 + B' ^ 3 = (p : ℤ) * q * C' ^ 3 := by
      have : (ℓ : ℤ) ^ 3 * (A' ^ 3 + B' ^ 3) = (ℓ : ℤ) ^ 3 * ((p : ℤ) * q * C' ^ 3) := by
        linear_combination h
      exact mul_left_cancel₀ (pow_ne_zero 3 hℓ0) this
    have hC' : C'.natAbs ≠ 0 := by
      intro h0; apply hC; rw [Int.natAbs_eq_zero.mp h0, mul_zero]
    have hlt : C'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have h2 := hℓ.two_le
      have h1 := Nat.pos_of_ne_zero hC'
      calc C'.natAbs < 2 * C'.natAbs := by omega
        _ ≤ ℓ * C'.natAbs := Nat.mul_le_mul_right _ h2
    exact hC (by rw [ih _ hlt A' B' C' rfl h', mul_zero])

end Main

/-! ## The eight-cube gap tuple -/

/-- `X³ + Y³ = 29283445 Z³` (`29283445 = 5 · 5856689`) forces `Z = 0`. -/
theorem eight_cube_no_solution (A B C : ℤ) (h : A ^ 3 + B ^ 3 = 29283445 * C ^ 3) : C = 0 :=
  no_solution (p := 5) (q := 5856689) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    A B C (by push_cast; linarith)

/-- No two rational cubes differ by `234267560 = 2³ · 5 · 5856689`. -/
theorem no_rational_cubes (a b : ℚ) : b ^ 3 - a ^ 3 ≠ 234267560 := by
  intro h
  set x := b / 2
  set y := -a / 2
  have hxy : x ^ 3 + y ^ 3 = 29283445 := by
    simp only [x, y]; linear_combination h / 8
  have hx := Rat.mul_den_eq_num x
  have hy := Rat.mul_den_eq_num y
  have hC : ((x.den : ℤ) * y.den) ≠ 0 := by positivity
  apply hC
  apply eight_cube_no_solution (x.num * y.den) (y.num * x.den)
  have : ((x.num * y.den : ℤ) : ℚ) ^ 3 + ((y.num * x.den : ℤ) : ℚ) ^ 3 =
      29283445 * (((x.den : ℤ) * y.den : ℤ) : ℚ) ^ 3 := by
    push_cast
    rw [← hx, ← hy]
    linear_combination ((x.den : ℚ) * y.den) ^ 3 * hxy
  exact_mod_cast this

/-- **The eight-cube gap tuple has no rational completion**: there is no rational grid, with any
base and any denominators, whose cube gaps are `(240597, 1147627)` along the rows and
`(4118877, 231536907)` along the columns. -/
theorem eight_cube_no_rational_grid (x : Fin 3 → Fin 3 → ℚ)
    (hx : ∀ i j, x i j ^ 3 = x 0 0 ^ 3 +
      ((BoundedGapDenominators.offs 4118877 231536907 i +
        BoundedGapDenominators.offs 240597 1147627 j : ℤ) : ℚ)) : False := by
  apply no_rational_cubes (x 0 2) (x 2 0)
  rw [hx 2 0, hx 0 2]
  have e1 : BoundedGapDenominators.offs 4118877 231536907 2 = 235655784 := rfl
  have e2 : BoundedGapDenominators.offs 240597 1147627 0 = 0 := rfl
  have e3 : BoundedGapDenominators.offs 4118877 231536907 0 = 0 := rfl
  have e4 : BoundedGapDenominators.offs 240597 1147627 2 = 1388224 := rfl
  rw [e1, e2, e3, e4]
  norm_num

/-- In particular no `FixedGapGrid` has the eight-cube gaps. -/
theorem eight_cube_not_fixedGapGrid (x : Fin 3 → Fin 3 → ℚ) :
    ¬ BoundedGapDenominators.FixedGapGrid 240597 1147627 4118877 231536907 x :=
  fun hx => eight_cube_no_rational_grid x hx.cube

end OMA.SemiMagicCubes.EightCubeDescent

#print axioms OMA.SemiMagicCubes.EightCubeDescent.e0
#print axioms OMA.SemiMagicCubes.EightCubeDescent.e1
#print axioms OMA.SemiMagicCubes.EightCubeDescent.split_descent
#print axioms OMA.SemiMagicCubes.EightCubeDescent.no_solution
#print axioms OMA.SemiMagicCubes.EightCubeDescent.eight_cube_no_solution
#print axioms OMA.SemiMagicCubes.EightCubeDescent.no_rational_cubes
#print axioms OMA.SemiMagicCubes.EightCubeDescent.eight_cube_no_rational_grid
#print axioms OMA.SemiMagicCubes.EightCubeDescent.eight_cube_not_fixedGapGrid
