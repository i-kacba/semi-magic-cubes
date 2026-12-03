import ExclusiveDiagonalWeakTwoTranslation

/-! # Prime-ideal valuations of the 2-descent map on `E : y² = x³ + 784`

`L = AdjoinRoot (X³ + 784) = ℚ(θ)` is a cubic number field (Mathlib's `NumberField` instance for
`AdjoinRoot` of an irreducible rational polynomial). `R = 𝓞 L` is its ring of integers and `V` is
the set of its nonzero primes (`HeightOneSpectrum`). This file proves, with no hypothesis:

* `dval_norm_sq`: `N_{L/ℚ}(dval P)` is a rational square (`norm_sub_theta`:
  `N(x − θ) = x³ + 784`).
* `dval_valuation_sq`: for every valuation `v` of `L` (any linearly ordered value group) with
  `v 2 = v 3 = v 7 = 1` and every `P ∈ E(ℚ)`, `v (dval P)` is a square. With `d = x − θ`,
  `y² = d · (d² + 3θd + 3θ²)` (`curve_factor`), and the constant term `3θ²` is a `v`-unit
  (`theta_unit`), so `v d` and `v (d² + 3θd + 3θ²)` are not both different from `1`.
* `dval_even`: for every prime `𝔭` of `𝓞 L` with `42 ∉ 𝔭`, the `𝔭`-adic valuation of `dval P`
  is even. `dval_even_of_not_above` states the hypothesis as "`𝔭` lies over none of `2ℤ`, `3ℤ`,
  `7ℤ`", and `dval_exponent_even` is the same fact for the exponent of `𝔭` in the principal
  fractional ideal `(dval P)`.
* `dval_ideal_split`: `(dval P) = 𝔞 𝔟²`, where `𝔞` has exponent `0` or `1` at every prime and
  exponent `0` at every prime not above 2, 3, 7.
* `dval_sUnit_mul_sq`: if `I ^ (2k+1)` is principal for every invertible fractional ideal `I`
  (the class group has odd exponent), then `dval P = u · s²` where `u` has valuation `1` at
  every prime not above 2, 3, 7. The class-group hypothesis is not proved here.

The ideal API (`principal`, `exponent`, `half`, `principal_valuation`) follows
`Scale133GenusTwoGlobalIdealHalves`, restated for this field. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal

open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalTorsion
  ExclusiveDiagonalWeakTwoTranslation Polynomial NumberField IsDedekindDomain FractionalIdeal
  IsLocalization
open scoped nonZeroDivisors WithZero

noncomputable section

/-- `L` is a number field. -/
theorem numberField_L : NumberField L := inferInstance

/-- `[L : ℚ] = 3`. -/
theorem finrank_L : Module.finrank ℚ L = 3 := by
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {fθ}) = 3
  rw [finrank_quotient_span_eq_natDegree, fθ_natDegree]

/-- **`N(x − θ) = x³ + 784`.** In the power basis, multiplication by `x − θ` is `x − M_θ`, and the
characteristic polynomial of `M_θ` is the minimal polynomial `X³ + 784`. The power basis carries
`AdjoinRoot`'s `ℚ`-algebra structure; `convert` identifies it with the field's (`Algebra ℚ L` is
a subsingleton). -/
theorem norm_sub_theta (x : ℚ) : Algebra.norm ℚ (ι x - θ) = x ^ 3 + 784 := by
  let pb := AdjoinRoot.powerBasis (K := ℚ) fθ_monic.ne_zero
  have h1 : Algebra.leftMulMatrix pb.basis (ι x) = Matrix.scalar (Fin pb.dim) x := by
    have h := (Algebra.leftMulMatrix pb.basis).commutes x
    rw [AdjoinRoot.algebraMap_eq, Matrix.algebraMap_eq_diagonal] at h
    rw [Matrix.scalar_apply]
    exact h
  have h2 : θ = pb.gen := (AdjoinRoot.powerBasis_gen fθ_monic.ne_zero).symm
  have hdet : (Algebra.leftMulMatrix pb.basis (ι x - θ)).det = x ^ 3 + 784 := by
    rw [_root_.map_sub, h1, h2, ← Matrix.eval_charpoly, charpoly_leftMulMatrix,
      AdjoinRoot.minpoly_powerBasis_gen_of_monic fθ_monic]
    simp [fθ]
  convert (Algebra.norm_eq_matrix_det pb.basis (ι x - θ)).trans hdet
  · rfl
  · exact Subsingleton.elim _ _

/-- **Norm restriction.** `N(dval P)` is a rational square: `1` at `O`, `y²` at `(x, y)`. -/
theorem dval_norm_sq (P : E.Point) : ∃ q : ℚ, Algebra.norm ℚ (dval P) = q ^ 2 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨1, by show Algebra.norm ℚ (1 : L) = 1 ^ 2; rw [map_one, one_pow]⟩
  · exact ⟨y, by rw [dval_some, norm_sub_theta, eqn h]⟩

section Valuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

/-- In a linearly ordered commutative group with zero, `a³ = 1` forces `a = 1`. -/
theorem eq_one_of_cube {a : Γ} (h : a ^ 3 = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with lt | eq | gt
  · exact absurd h (pow_lt_one₀ zero_le lt (by decide)).ne
  · exact eq
  · exact absurd h (one_lt_pow₀ gt (by decide)).ne'

/-- `θ³ = −2⁴·7²`, so `θ` is a unit wherever 2 and 7 are. -/
theorem theta_unit (h2 : v 2 = 1) (h7 : v 7 = 1) : v θ = 1 := by
  apply eq_one_of_cube
  rw [← map_pow, hθ, Valuation.map_neg, show (784 : L) = 2 ^ 4 * 7 ^ 2 by norm_num, map_mul,
    map_pow, map_pow, h2, h7, one_pow, one_pow, one_mul]

/-- The curve equation over `L`: `y² = d (d² + 3θd + 3θ²)` with `d = x − θ`. -/
theorem curve_factor {x y : ℚ} (h : y ^ 2 = x ^ 3 + 784) :
    ι y ^ 2 = (ι x - θ) * ((ι x - θ) ^ 2 + 3 * θ * (ι x - θ) + 3 * θ ^ 2) := by
  have h' := congrArg ι h
  simp only [map_pow, map_add, map_ofNat] at h'
  linear_combination h' + hθ

/-- **Square valuations away from 2, 3, 7.** For every valuation `v` of `L` with
`v 2 = v 3 = v 7 = 1` and every rational point `P`, `v (dval P)` is a square. -/
theorem dval_valuation_sq (h2 : v 2 = 1) (h3 : v 3 = 1) (h7 : v 7 = 1) (P : E.Point) :
    ∃ t : Γ, v (dval P) = t ^ 2 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨1, by show v 1 = 1 ^ 2; rw [map_one, one_pow]⟩
  rw [dval_some]
  have ht := theta_unit v h2 h7
  have hq : v (3 * θ ^ 2) = 1 := by rw [map_mul, map_pow, h3, ht, one_pow, one_mul]
  have ha : v (3 * θ) ≤ 1 := by rw [map_mul, h3, ht, one_mul]
  have val := congrArg v (curve_factor (eqn h))
  set d := ι x - θ
  rw [map_pow, map_mul] at val
  rcases lt_trichotomy (v d) 1 with small | one | big
  · have ad : v (3 * θ * d) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ha zero_le small
    have d2 : v (d ^ 2) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le small (by decide)
    have top : v (d ^ 2 + 3 * θ * d + 3 * θ ^ 2) = 1 :=
      (v.map_add_eq_of_lt_right ((v.map_add_lt d2 ad).trans_eq hq.symm)).trans hq
    rw [top, mul_one] at val
    exact ⟨v (ι y), val.symm⟩
  · exact ⟨1, by rw [one, one_pow]⟩
  · have grow : v d < v d ^ 2 := lt_self_pow₀ big (by decide)
    have ad : v (3 * θ * d) < v (d ^ 2) := by
      rw [map_mul, map_pow]; exact (mul_le_of_le_one_left zero_le ha).trans_lt grow
    have dq : v (d ^ 2 + 3 * θ * d) = v d ^ 2 := by rw [v.map_add_eq_of_lt_left ad, map_pow]
    have top : v (d ^ 2 + 3 * θ * d + 3 * θ ^ 2) = v d ^ 2 :=
      (v.map_add_eq_of_lt_left (by rw [hq, dq]; exact big.trans grow)).trans dq
    rw [top] at val
    refine ⟨v (ι y) / v d, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero _ (zero_lt_one.trans big).ne')]
    exact val.symm

end Valuation

/-- The ring of integers of `L`. -/
abbrev R := 𝓞 L

/-- The nonzero primes of `𝓞 L`. -/
abbrev V := HeightOneSpectrum R

/-- A prime of `𝓞 L` contains `42` iff it contains `2`, `3` or `7`. -/
theorem mem_42_iff (v : V) :
    (42 : R) ∈ v.asIdeal ↔ (2 : R) ∈ v.asIdeal ∨ (3 : R) ∈ v.asIdeal ∨ (7 : R) ∈ v.asIdeal := by
  rw [show (42 : R) = 2 * (3 * 7) by norm_num, v.isPrime.mul_mem_iff_mem_or_mem,
    v.isPrime.mul_mem_iff_mem_or_mem]

/-- For a rational prime `p`, a prime `𝔭` of `𝓞 L` lies over `pℤ` iff `p ∈ 𝔭`. -/
theorem liesOver_iff_mem (v : V) {p : ℕ} (hp : p.Prime) :
    v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ↔ (p : R) ∈ v.asIdeal := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hp'.ne_zero).mpr hp').isMaximal (by simpa using hp'.ne_zero)
  have md : Ideal.map (algebraMap ℤ R) (Ideal.span {(p : ℤ)}) = Ideal.span {(p : R)} := by
    simp [Ideal.map_span]
  rw [Ideal.liesOver_iff_dvd_map v.isPrime.ne_top, md, Ideal.dvd_iff_le,
    Ideal.span_singleton_le_iff_mem]

/-- **Even valuations away from 2, 3, 7.** For every prime `𝔭` of `𝓞 L` with `42 ∉ 𝔭` and
every rational point `P`, the `𝔭`-adic valuation of `dval P` is even. -/
theorem dval_even (P : E.Point) (v : V) (hv : (42 : R) ∉ v.asIdeal) :
    Even (WithZero.log (v.valuation L (dval P))) := by
  rw [mem_42_iff, not_or, not_or] at hv
  obtain ⟨h2, h3, h7⟩ := hv
  have u2 : v.valuation L 2 = 1 := by
    simpa only [map_ofNat] using (v.valuation_eq_one_iff_notMem (K := L)).mpr h2
  have u3 : v.valuation L 3 = 1 := by
    simpa only [map_ofNat] using (v.valuation_eq_one_iff_notMem (K := L)).mpr h3
  have u7 : v.valuation L 7 = 1 := by
    simpa only [map_ofNat] using (v.valuation_eq_one_iff_notMem (K := L)).mpr h7
  obtain ⟨t, ht⟩ := dval_valuation_sq (v.valuation L) u2 u3 u7 P
  rw [ht, WithZero.log_pow]
  exact ⟨WithZero.log t, two_nsmul _⟩

/-- `dval_even` for primes lying over none of `2ℤ`, `3ℤ`, `7ℤ`. -/
theorem dval_even_of_not_above (P : E.Point) (v : V)
    (hv : ∀ p ∈ ({2, 3, 7} : Finset ℕ), ¬ v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    Even (WithZero.log (v.valuation L (dval P))) := by
  apply dval_even P v
  rw [mem_42_iff]
  rintro (h | h | h)
  · exact hv 2 (by simp) ((liesOver_iff_mem v Nat.prime_two).mpr (by exact_mod_cast h))
  · exact hv 3 (by simp) ((liesOver_iff_mem v Nat.prime_three).mpr (by exact_mod_cast h))
  · exact hv 7 (by simp) ((liesOver_iff_mem v (by decide : Nat.Prime 7)).mpr (by exact_mod_cast h))

/-! ### Fractional ideals -/

/-- Fractional ideals of `𝓞 L` in `L`. -/
abbrev FI := FractionalIdeal R⁰ L

/-- Invertible fractional ideals. -/
abbrev J := FIˣ

/-- Principal fractional ideals. -/
abbrev principal : Lˣ →* J := toPrincipalIdeal R L

/-- The exponent of the prime `v` in `I`. -/
abbrev exponent (I : J) (v : V) : ℤ := count L v (I : FI)

/-- The `v`-adic valuation of `x` is `exp (−e)`, `e` the exponent of `v` in `(x)`. -/
theorem principal_valuation (x : Lˣ) (v : V) :
    v.valuation L (x : L) = WithZero.exp (-(exponent (principal x) v)) := by
  obtain ⟨n, d, eq⟩ := IsLocalization.exists_mk'_eq R⁰ (x : L)
  have dn : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have nn : n ≠ 0 := by
    intro hn; apply x.ne_zero; rw [← eq, IsFractionRing.mk'_eq_div, hn, map_zero, zero_div]
  have repr : ((principal x : J) : FI) =
      spanSingleton R⁰ ((algebraMap R L) d.val)⁻¹ * ↑(Ideal.span {n}) := by
    rw [coe_toPrincipalIdeal, coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, ← eq,
      IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [show exponent (principal x) v = _ from count_well_defined L v (principal x).ne_zero repr,
    ← eq, HeightOneSpectrum.valuation_of_mk', v.intValuation_if_neg nn, v.intValuation_if_neg dn,
    ← WithZero.exp_sub]
  congr 1; omega

theorem exponent_div (I H : J) (v : V) : exponent (I / H) v = exponent I v - exponent H v := by
  unfold exponent
  rw [div_eq_mul_inv, Units.val_mul, count_mul L v I.ne_zero (H⁻¹).ne_zero,
    Units.val_inv_eq_inv_val, count_inv, sub_eq_add_neg]

theorem exponent_pow (I : J) (n : ℕ) (v : V) : exponent (I ^ n) v = n * exponent I v := by
  change count L v ((I : FI) ^ n) = _
  rw [count_pow]

/-- Halved exponents (rounded down), a finitely supported function. -/
def halfExps (I : J) : V →₀ ℤ :=
  let h := FractionalIdeal.finite_factors (I : FI)
  (Finsupp.mk h.toFinset (exponent I) (fun _ => h.mem_toFinset)).mapRange (· / 2) (by decide)

/-- The fractional ideal with exponents `⌊e_v / 2⌋`. -/
def half (I : J) : J := Units.mk0 ((halfExps I).prod fun v n => (v.asIdeal : FI) ^ n) (by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  exact fun v _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot))

theorem exponent_half (I : J) (v : V) : exponent (half I) v = exponent I v / 2 := by
  change count L v ((halfExps I).prod fun v n => (v.asIdeal : FI) ^ n) = _
  rw [count_finsuppProd]
  rfl

/-- `dval P` as a unit of `L`. -/
def dvalUnit (P : E.Point) : Lˣ := Units.mk0 (dval P) (dval_ne P)

/-- **Even exponents.** The exponent of every prime `𝔭 ∌ 42` in `(dval P)` is even. -/
theorem dval_exponent_even (P : E.Point) (v : V) (hv : (42 : R) ∉ v.asIdeal) :
    Even (exponent (principal (dvalUnit P)) v) := by
  have h := dval_even P v hv
  rw [show dval P = ((dvalUnit P : Lˣ) : L) from rfl, principal_valuation, WithZero.log_exp] at h
  exact even_neg.mp h

/-- **`(dval P) = 𝔞 𝔟²`** with `𝔞 = (dval P) / 𝔟²` of exponent `e_v mod 2` everywhere, hence `0`
at every prime not above 2, 3, 7. -/
theorem dval_ideal_split (P : E.Point) : ∃ B : J, ∀ v : V,
    exponent (principal (dvalUnit P) / B ^ 2) v = exponent (principal (dvalUnit P)) v % 2 ∧
    ((42 : R) ∉ v.asIdeal → exponent (principal (dvalUnit P) / B ^ 2) v = 0) := by
  refine ⟨half (principal (dvalUnit P)), fun v => ?_⟩
  have e : exponent (principal (dvalUnit P) / half (principal (dvalUnit P)) ^ 2) v =
      exponent (principal (dvalUnit P)) v % 2 := by
    rw [exponent_div, exponent_pow, exponent_half]; push_cast; omega
  refine ⟨e, fun hv => ?_⟩
  obtain ⟨r, hr⟩ := dval_exponent_even P v hv
  rw [e]; omega

/-- **`S`-unit reduction under an odd class-group exponent.** If `I ^ (2k+1)` is principal for
every invertible fractional ideal, then `dval P = u · s²` with `v u = 1` at every prime `v` not
above 2, 3, 7. Take `(dval P) = 𝔞𝔟²`, `𝔟^(2k+1) = (β)` and `u = dval P ^ (2k+1) / β²`, whose
ideal is `𝔞^(2k+1)`. -/
theorem dval_sUnit_mul_sq (k : ℕ) (hcl : ∀ I : J, I ^ (2 * k + 1) ∈ principal.range)
    (P : E.Point) : ∃ u : Lˣ, (∀ v : V, (42 : R) ∉ v.asIdeal → v.valuation L (u : L) = 1) ∧
      ∃ s : L, dval P = u * s ^ 2 := by
  obtain ⟨B, hB⟩ := dval_ideal_split P
  obtain ⟨β, hβ⟩ := MonoidHom.mem_range.mp (hcl B)
  refine ⟨dvalUnit P ^ (2 * k + 1) / β ^ 2, fun v hv => ?_, ((β / dvalUnit P ^ k : Lˣ) : L), ?_⟩
  · have hp : principal (dvalUnit P ^ (2 * k + 1) / β ^ 2) =
        (principal (dvalUnit P) / B ^ 2) ^ (2 * k + 1) := by
      rw [_root_.map_div, map_pow, map_pow, hβ, div_pow, pow_right_comm]
    rw [principal_valuation, hp, exponent_pow, (hB v).2 hv, mul_zero, neg_zero, WithZero.exp_zero]
  · show (dvalUnit P : L) = _
    have h0 : (dvalUnit P : L) ≠ 0 := (dvalUnit P).ne_zero
    have hb : (β : L) ≠ 0 := β.ne_zero
    push_cast
    field_simp
    ring

end

end OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.numberField_L
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.finrank_L
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.norm_sub_theta
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.dval_norm_sq
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.eq_one_of_cube
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.theta_unit
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.curve_factor
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.dval_valuation_sq
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.mem_42_iff
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.liesOver_iff_mem
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.dval_even
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.dval_even_of_not_above
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.principal_valuation
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.exponent_div
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.exponent_pow
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.exponent_half
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.dval_exponent_even
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.dval_ideal_split
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdeal.dval_sUnit_mul_sq
