import RectangleQuotientRankDual

/-!
# Unique factorization for the dual class of the 64477/67 descent

`RectangleQuotientRankDual.DualClass` is proved here in the Eisenstein integers `𝓞 K`,
`K = ℚ(ζ₃)`. The inputs from Mathlib are class number one
(`IsCyclotomicExtension.Rat.three_pid`) and the units `±η^k`
(`IsCyclotomicExtension.Rat.Three.Units.mem`).

For a point `(t : v : w)` of `H : t³ − v³ − 402tvw = 2228303971544 w³` write
`ℓ₀ = t − v − 134w`, `X = L₁(η) = (v − 134w) + (t + v)η` and `X̄ = L₁(η²)`. Then
`ℓ₀ X X̄ = κ w³` (`prod_eq`), `κ = 2228301565440 = 2⁹·3·5·19·67·113·2017`.

* `common_prime_dvd`: for a primitive point, a prime of `𝓞 K` dividing two of `ℓ₀, X, X̄`
  divides `κ`. Its support is that of the discriminant `3κ`, since `3 ∣ κ`.
* `kappa_eq`: `κ = −η²·2⁹·5·113·λ²·∏ π π̄` with `λ = η − 1` and `π π̄ = 19, 67, 2017`. The ten
  factors are irreducible (`irreducible_of_znorm`, `irreducible_inert`).
* `cube_part`: `X = 2^n₁ 5^n₂ 113^n₃ λ^n₄ ∏ π^a π̄^b · d³ u` with `u` a unit. Equivalently,
  `v_q(X) ≡ 0 (mod 3)` at every prime `q ∤ 3κ`.
* `dualClass : DualClass`. Every case is covered:
  - units `±η^k`;
  - `λ = −η²√−3` and `λ² = −3η`;
  - the inert primes `2, 5, 113`, which are rational;
  - `π^a π̄^b = p^{min(a,b)}·ρ·γ³` with `ρ ∈ {1, π, π², π̄, π̄²}`.
* `dualDescent : DualDescent`.
-/

namespace OMA.SemiMagicCubes.RectangleQuotientRankFactorization

open RectangleQuotientRankDual NumberField

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

/-! ## Integer facts -/

/-- A primitive triple satisfies a Bézout relation. -/
lemma primitive_bezout {t v w : ℤ} (h : Primitive t v w) :
    ∃ a b c : ℤ, a * t + b * v + c * w = 1 := by
  have hg : Int.gcd ((Int.gcd t v : ℕ) : ℤ) w = 1 := by
    by_contra hg
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have h1 : (p : ℤ) ∣ ((Int.gcd t v : ℕ) : ℤ) :=
      (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left _ _)
    exact h p hp ⟨h1.trans (Int.gcd_dvd_left t v), h1.trans (Int.gcd_dvd_right t v),
      (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right _ _)⟩
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
  exact ⟨x * Int.gcdA t v, x * Int.gcdB t v, y, by
    linear_combination hxy - x * Int.gcd_eq_gcd_ab t v⟩

lemma znorm_nonneg (x : ℤ × ℤ) : 0 ≤ znorm x := by
  simp only [znorm]; nlinarith [sq_nonneg (x.1 - x.2), sq_nonneg x.1, sq_nonneg x.2]

lemma zmul_zconj (x : ℤ × ℤ) : zmul x (zconj x) = (znorm x, 0) := by
  simp only [zmul, zconj, znorm, Prod.mk.injEq]; constructor <;> ring

/-- A norm is never `2` modulo 3. -/
lemma znorm_mod_three (x : ℤ × ℤ) : znorm x % 3 ≠ 2 := by
  intro hx
  obtain ⟨q, hq⟩ : ∃ q, znorm x = 2 + 3 * q := ⟨znorm x / 3, by omega⟩
  have h1 : ((x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2 : ℤ) : ZMod 3) = ((2 + 3 * q : ℤ) : ZMod 3) := by
    rw [← hq]; rfl
  push_cast at h1
  have key : ∀ a b c : ZMod 3, a ^ 2 - a * b + b ^ 2 ≠ 2 + 3 * c := by decide
  exact key _ _ _ h1

/-! ## The Eisenstein integers -/

section Eisenstein

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma eta_rel : (η : 𝓞 K) ^ 2 + η + 1 = 0 :=
  IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one hζ

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma eta_cube : (η : 𝓞 K) ^ 3 = 1 := hζ.toInteger_cube_eq_one

/-- Every element of `𝓞 K` is `a + bη`. -/
lemma coords (x : 𝓞 K) : ∃ a b : ℤ, x = a + b * η := by
  obtain ⟨f, hf, hx⟩ := hζ.integralPowerBasis.exists_eq_aeval x
  rw [hζ.integralPowerBasis_dim, Nat.totient_prime Nat.prime_three] at hf
  have hf' := Polynomial.eq_X_add_C_of_natDegree_le_one (show f.natDegree ≤ 1 by omega)
  rw [hf', hζ.integralPowerBasis_gen] at hx
  refine ⟨f.coeff 0, f.coeff 1, ?_⟩
  rw [hx]
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
  ring

lemma ev_surj (x : 𝓞 K) : ∃ y : ℤ × ℤ, ev (η : 𝓞 K) y = x := by
  obtain ⟨a, b, rfl⟩ := coords hζ x
  exact ⟨(a, b), rfl⟩

omit [IsCyclotomicExtension {3} ℚ K] in
/-- Pairs are coordinates: `ev η` is injective. -/
lemma ev_inj {x y : ℤ × ℤ} (h : ev (η : 𝓞 K) x = ev η y) : x = y := by
  have h0 : ev (η : 𝓞 K) (x.1 - y.1, x.2 - y.2) = 0 := by
    simp only [ev] at h ⊢; push_cast; linear_combination h
  have hn := ev_norm (eta_rel hζ) (x.1 - y.1, x.2 - y.2)
  rw [h0, zero_mul] at hn
  have hz : znorm (x.1 - y.1, x.2 - y.2) = 0 := by exact_mod_cast hn.symm
  have h2 := znorm_eq_zero hz
  simp only [Prod.mk.injEq, sub_eq_zero] at h2
  exact Prod.ext h2.1 h2.2

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma ev_mul_conj (x : ℤ × ℤ) : ev (η : 𝓞 K) x * ev η (zconj x) = (znorm x : 𝓞 K) := by
  rw [← ev_zmul (eta_rel hζ), zmul_zconj]; simp [ev]

lemma isUnit_of_znorm {x : ℤ × ℤ} (h : znorm x = 1) : IsUnit (ev (η : 𝓞 K) x) :=
  IsUnit.of_mul_eq_one (ev (η : 𝓞 K) (zconj x)) (by rw [ev_mul_conj hζ, h, Int.cast_one])

lemma znorm_of_isUnit {x : ℤ × ℤ} (h : IsUnit (ev (η : 𝓞 K) x)) : znorm x = 1 := by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  obtain ⟨y', rfl⟩ := ev_surj hζ y
  have h1 : zmul x y' = (1, 0) := ev_inj hζ (by rw [ev_zmul (eta_rel hζ), hy]; simp [ev])
  have h2 := congrArg znorm h1
  rw [znorm_zmul] at h2
  exact Int.eq_one_of_mul_eq_one_right (znorm_nonneg x) (by rw [h2]; simp [znorm])

/-- An element of prime norm is irreducible. -/
lemma irreducible_of_znorm {x : ℤ × ℤ} (hp : (znorm x).natAbs.Prime) :
    Irreducible (ev (η : 𝓞 K) x) := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [znorm_of_isUnit hζ hu] at hp; exact Nat.not_prime_one (by simpa using hp)
  · obtain ⟨a', rfl⟩ := ev_surj hζ a
    obtain ⟨b', rfl⟩ := ev_surj hζ b
    have hx : x = zmul a' b' := ev_inj hζ (by rw [ev_zmul (eta_rel hζ)]; exact hab)
    rw [hx, znorm_zmul, Int.natAbs_mul] at hp
    have one_of : ∀ y : ℤ × ℤ, (znorm y).natAbs = 1 → znorm y = 1 := fun y hy => by
      have h2 := Int.natAbs_of_nonneg (znorm_nonneg y)
      rw [hy] at h2; exact_mod_cast h2.symm
    rcases Nat.prime_mul_iff.mp hp with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inr (isUnit_of_znorm hζ (one_of b' h1))
    · exact Or.inl (isUnit_of_znorm hζ (one_of a' h1))

include hζ in
/-- A rational prime `p ≡ 2 (mod 3)` stays irreducible. -/
lemma irreducible_inert {p : ℕ} (hp : p.Prime) (h3 : (p : ℤ) % 3 = 2) :
    Irreducible (p : 𝓞 K) := by
  have hpe : (p : 𝓞 K) = ev (η : 𝓞 K) ((p : ℤ), 0) := by simp [ev]
  have hn : znorm ((p : ℤ), 0) = (p : ℤ) ^ 2 := by simp only [znorm]; ring
  rw [hpe]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := znorm_of_isUnit hζ hu
    rw [hn] at h1
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  · obtain ⟨a', rfl⟩ := ev_surj hζ a
    obtain ⟨b', rfl⟩ := ev_surj hζ b
    have hx : ((p : ℤ), (0 : ℤ)) = zmul a' b' :=
      ev_inj hζ (by rw [ev_zmul (eta_rel hζ)]; exact hab)
    have hab' : znorm a' * znorm b' = (p : ℤ) ^ 2 := by rw [← znorm_zmul, ← hx, hn]
    by_contra hcon
    rw [not_or] at hcon
    have ha1 : znorm a' ≠ 1 := fun h => hcon.1 (isUnit_of_znorm hζ h)
    have hb1 : znorm b' ≠ 1 := fun h => hcon.2 (isUnit_of_znorm hζ h)
    have hdvd : (znorm a').natAbs ∣ p ^ 2 := by
      have h' := Int.natAbs_dvd_natAbs.mpr (Dvd.intro _ hab' : znorm a' ∣ (p : ℤ) ^ 2)
      simpa [Int.natAbs_pow] using h'
    obtain ⟨m, hm, hm'⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hza : znorm a' = (p : ℤ) ^ m := by
      have h2 := Int.natAbs_of_nonneg (znorm_nonneg a')
      rw [hm'] at h2; push_cast at h2; exact h2.symm
    interval_cases m
    · exact ha1 (by rw [hza, pow_zero])
    · exact znorm_mod_three a' (by rw [hza, pow_one]; exact h3)
    · apply hb1
      rw [hza] at hab'
      have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
      exact mul_left_cancel₀ hp0 (by rw [hab', mul_one])

/-- The ramified prime `λ = η − 1`, of norm 3. -/
lemma lam_irreducible : Irreducible ((η : 𝓞 K) - 1) := by
  have h : ((η : 𝓞 K) - 1) = ev (η : 𝓞 K) (-1, 1) := by simp only [ev]; push_cast; ring
  rw [h]; exact irreducible_of_znorm hζ (by norm_num [znorm])

/-! ### The prime factors of `κ` -/

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma znorm_casts : ((znorm (5, 3) : ℤ) : 𝓞 K) = 19 ∧ ((znorm (9, 7) : ℤ) : 𝓞 K) = 67 ∧
    ((znorm (48, 41) : ℤ) : 𝓞 K) = 2017 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [znorm] <;> norm_num

/-- `κ = −η² · 2⁹·5·113·λ²·(π₁₉π̄₁₉)(π₆₇π̄₆₇)(π₂₀₁₇π̄₂₀₁₇)`. -/
lemma kappa_eq : (2228301565440 : 𝓞 K) = -((η : 𝓞 K) ^ 2) * (2 ^ 9 * 5 * 113 * ((η : 𝓞 K) - 1) ^ 2 *
    (ev (η : 𝓞 K) (5, 3) * ev η (zconj (5, 3))) * (ev (η : 𝓞 K) (9, 7) * ev η (zconj (9, 7))) *
    (ev (η : 𝓞 K) (48, 41) * ev η (zconj (48, 41)))) := by
  obtain ⟨z1, z2, z3⟩ := znorm_casts (K := K)
  rw [ev_mul_conj hζ, ev_mul_conj hζ, ev_mul_conj hζ, z1, z2, z3]
  linear_combination 742767188480 * ((η : 𝓞 K) ^ 2 - 3 * η + 3) * eta_rel hζ

/-- Each of the ten prime factors divides `κ`. -/
lemma bad_dvd : (2 : 𝓞 K) ∣ 2228301565440 ∧ (5 : 𝓞 K) ∣ 2228301565440 ∧
    (113 : 𝓞 K) ∣ 2228301565440 ∧ ((η : 𝓞 K) - 1) ∣ 2228301565440 ∧
    ev (η : 𝓞 K) (5, 3) ∣ 2228301565440 ∧ ev (η : 𝓞 K) (zconj (5, 3)) ∣ 2228301565440 ∧
    ev (η : 𝓞 K) (9, 7) ∣ 2228301565440 ∧ ev (η : 𝓞 K) (zconj (9, 7)) ∣ 2228301565440 ∧
    ev (η : 𝓞 K) (48, 41) ∣ 2228301565440 ∧ ev (η : 𝓞 K) (zconj (48, 41)) ∣ 2228301565440 := by
  obtain ⟨z1, z2, z3⟩ := znorm_casts (K := K)
  have m := ev_mul_conj hζ
  refine ⟨⟨1114150782720, by norm_num⟩, ⟨445660313088, by norm_num⟩, ⟨19719482880, by norm_num⟩,
    ⟨-((η : 𝓞 K) ^ 2) * (η - 1) * 742767188480, by
      linear_combination 742767188480 * ((η : 𝓞 K) ^ 2 - 3 * η + 3) * eta_rel hζ⟩,
    ⟨ev η (zconj (5, 3)) * 117279029760, by rw [← mul_assoc, m, z1]; norm_num⟩,
    ⟨ev η (5, 3) * 117279029760, by
      rw [← mul_assoc, mul_comm (ev (η : 𝓞 K) (zconj (5, 3))), m, z1]; norm_num⟩,
    ⟨ev η (zconj (9, 7)) * 33258232320, by rw [← mul_assoc, m, z2]; norm_num⟩,
    ⟨ev η (9, 7) * 33258232320, by
      rw [← mul_assoc, mul_comm (ev (η : 𝓞 K) (zconj (9, 7))), m, z2]; norm_num⟩,
    ⟨ev η (zconj (48, 41)) * 1104760320, by rw [← mul_assoc, m, z3]; norm_num⟩,
    ⟨ev η (48, 41) * 1104760320, by
      rw [← mul_assoc, mul_comm (ev (η : 𝓞 K) (zconj (48, 41))), m, z3]; norm_num⟩⟩

/-- If none of the ten prime factors of `κ` divides `G`, no prime divisor of `G` divides `κ`:
it would be associated to one of them. -/
lemma not_dvd_kappa {z G : 𝓞 K} (hz : Prime z) (hzG : z ∣ G) (n2 : ¬ (2 : 𝓞 K) ∣ G)
    (n5 : ¬ (5 : 𝓞 K) ∣ G) (n113 : ¬ (113 : 𝓞 K) ∣ G) (nl : ¬ ((η : 𝓞 K) - 1) ∣ G)
    (nP1 : ¬ ev (η : 𝓞 K) (5, 3) ∣ G) (nQ1 : ¬ ev (η : 𝓞 K) (zconj (5, 3)) ∣ G)
    (nP2 : ¬ ev (η : 𝓞 K) (9, 7) ∣ G) (nQ2 : ¬ ev (η : 𝓞 K) (zconj (9, 7)) ∣ G)
    (nP3 : ¬ ev (η : 𝓞 K) (48, 41) ∣ G) (nQ3 : ¬ ev (η : 𝓞 K) (zconj (48, 41)) ∣ G) :
    ¬ z ∣ (2228301565440 : 𝓞 K) := by
  intro h
  rw [kappa_eq hζ] at h
  have key : ∀ b : 𝓞 K, Irreducible b → ¬ b ∣ G → ¬ z ∣ b := fun b ib hb hzb =>
    hb ((hz.irreducible.associated_of_dvd ib hzb).symm.dvd.trans hzG)
  have hu : IsUnit (-((η : 𝓞 K) ^ 2)) :=
    IsUnit.of_mul_eq_one (-(η : 𝓞 K)) (by linear_combination eta_cube hζ)
  have i2 : Irreducible (2 : 𝓞 K) := by
    simpa using irreducible_inert hζ Nat.prime_two (by norm_num)
  have i5 : Irreducible (5 : 𝓞 K) := by
    simpa using irreducible_inert hζ (p := 5) (by norm_num) (by norm_num)
  have i113 : Irreducible (113 : 𝓞 K) := by
    simpa using irreducible_inert hζ (p := 113) (by norm_num) (by norm_num)
  rcases hz.dvd_or_dvd h with h | h
  · exact hz.not_isUnit (isUnit_of_dvd_unit h hu)
  rcases hz.dvd_or_dvd h with h | h
  · rcases hz.dvd_or_dvd h with h | h
    · rcases hz.dvd_or_dvd h with h | h
      · rcases hz.dvd_or_dvd h with h | h
        · rcases hz.dvd_or_dvd h with h | h
          · rcases hz.dvd_or_dvd h with h | h
            · exact key _ i2 n2 (hz.dvd_of_dvd_pow h)
            · exact key _ i5 n5 h
          · exact key _ i113 n113 h
        · exact key _ (lam_irreducible hζ) nl (hz.dvd_of_dvd_pow h)
      · rcases hz.dvd_or_dvd h with h | h
        · exact key _ (irreducible_of_znorm hζ (by norm_num [znorm])) nP1 h
        · exact key _ (irreducible_of_znorm hζ (by norm_num [znorm, zconj])) nQ1 h
    · rcases hz.dvd_or_dvd h with h | h
      · exact key _ (irreducible_of_znorm hζ (by norm_num [znorm])) nP2 h
      · exact key _ (irreducible_of_znorm hζ (by norm_num [znorm, zconj])) nQ2 h
  · rcases hz.dvd_or_dvd h with h | h
    · exact key _ (irreducible_of_znorm hζ (by norm_num [znorm])) nP3 h
    · exact key _ (irreducible_of_znorm hζ (by norm_num [znorm, zconj])) nQ3 h

/-! ### The common-prime support -/

omit [IsCyclotomicExtension {3} ℚ K] in
/-- `ℓ₀ · X · X̄ = κ w³` on `H`. -/
lemma prod_eq {t v w : ℤ} (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) :
    ((t : 𝓞 K) - v - 134 * w) * (ev (η : 𝓞 K) (L1 t v w) * ev ((η : 𝓞 K) ^ 2) (L1 t v w)) =
      2228301565440 * (w : 𝓞 K) ^ 3 := by
  rw [ev_norm (eta_rel hζ)]
  have h : (t - v - 134 * w) * znorm (L1 t v w) = 2228301565440 * w ^ 3 := by
    linear_combination norm_L1 t v w + hH
  exact_mod_cast h

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- The support argument for arbitrary `T, V, W`: with `ℓ₀ X X̄ = κ W³` and `(T, V, W)`
generating the unit ideal, no prime `z ∤ κ` divides two of `ℓ₀, X, X̄`. -/
lemma support_aux {T V W κ z : 𝓞 K} (hz : Prime z) (hκ : ¬ z ∣ κ) (h3 : (3 : 𝓞 K) ∣ κ)
    (hprod : (T - V - 134 * W) * (((V - 134 * W) + (T + V) * η) *
      ((V - 134 * W) + (T + V) * η ^ 2)) = κ * W ^ 3)
    (hbez : ∃ a b c : 𝓞 K, a * T + b * V + c * W = 1) :
    ¬ (z ∣ (V - 134 * W) + (T + V) * η ∧ z ∣ T - V - 134 * W) ∧
    ¬ (z ∣ (V - 134 * W) + (T + V) * η ∧ z ∣ (V - 134 * W) + (T + V) * η ^ 2) ∧
    ¬ (z ∣ T - V - 134 * W ∧ z ∣ (V - 134 * W) + (T + V) * η ^ 2) := by
  obtain ⟨a, b, c, hbez⟩ := hbez
  have hrel := eta_rel hζ
  have hz3 : ¬ z ∣ 3 := fun h => hκ (h.trans h3)
  have hW : ∀ y, z ∣ y → y ∣ κ * W ^ 3 → z ∣ W := fun y hy hyk =>
    hz.dvd_of_dvd_pow ((hz.dvd_or_dvd (hy.trans hyk)).resolve_left hκ)
  have hfin : z ∣ T → z ∣ V → z ∣ W → False := fun h1 h2 h3' =>
    hz.not_isUnit (isUnit_of_dvd_one (by
      rw [← hbez]; exact dvd_add (dvd_add (h1.mul_left a) (h2.mul_left b)) (h3'.mul_left c)))
  have hsq : ∀ y : 𝓞 K, y * y = -3 → z ∣ y → False := fun y hy hzy => hz3 (by
    have e : (3 : 𝓞 K) = -(y * y) := by rw [hy, neg_neg]
    rw [e]; exact dvd_neg.mpr (dvd_mul_of_dvd_left hzy y))
  refine ⟨fun ⟨hX, hA⟩ => ?_, fun ⟨hX, hY⟩ => ?_, fun ⟨hA, hY⟩ => ?_⟩
  · have hW' := hW _ hA ⟨_, hprod.symm⟩
    have hTV : z ∣ T - V := by
      have e : T - V = (T - V - 134 * W) + 134 * W := by ring
      rw [e]; exact dvd_add hA (hW'.mul_left _)
    have hV : z ∣ V := by
      have e : V * (1 + 2 * η) = ((V - 134 * W) + (T + V) * η) - (T - V - 134 * W) * η +
          134 * W * (1 - η) := by ring
      have h1 : z ∣ V * (1 + 2 * η) := by
        rw [e]; exact dvd_add (dvd_sub hX (hA.mul_right _)) ((hW'.mul_left _).mul_right _)
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination 4 * hrel) h1).elim
    have hT : z ∣ T := by
      have e : T = (T - V) + V := by ring
      rw [e]; exact dvd_add hTV hV
    exact hfin hT hV hW'
  · have hW' := hW _ hX ⟨(T - V - 134 * W) * ((V - 134 * W) + (T + V) * η ^ 2), by
      rw [← hprod]; ring⟩
    have hS : z ∣ T + V := by
      have e : (T + V) * (η - η ^ 2) =
          ((V - 134 * W) + (T + V) * η) - ((V - 134 * W) + (T + V) * η ^ 2) := by ring
      have h1 : z ∣ (T + V) * (η - η ^ 2) := by rw [e]; exact dvd_sub hX hY
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination ((η : 𝓞 K) ^ 2 - 3 * η + 3) * hrel) h1).elim
    have hV : z ∣ V := by
      have e : V = ((V - 134 * W) + (T + V) * η) + 134 * W - (T + V) * η := by ring
      rw [e]; exact dvd_sub (dvd_add hX (hW'.mul_left _)) (hS.mul_right _)
    have hT : z ∣ T := by
      have e : T = (T + V) - V := by ring
      rw [e]; exact dvd_sub hS hV
    exact hfin hT hV hW'
  · have hW' := hW _ hA ⟨_, hprod.symm⟩
    have hTV : z ∣ T - V := by
      have e : T - V = (T - V - 134 * W) + 134 * W := by ring
      rw [e]; exact dvd_add hA (hW'.mul_left _)
    have hV : z ∣ V := by
      have e : V * (1 + 2 * η ^ 2) = ((V - 134 * W) + (T + V) * η ^ 2) -
          (T - V - 134 * W) * η ^ 2 + 134 * W * (1 - η ^ 2) := by ring
      have h1 : z ∣ V * (1 + 2 * η ^ 2) := by
        rw [e]; exact dvd_add (dvd_sub hY (hA.mul_right _)) ((hW'.mul_left _).mul_right _)
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination 4 * ((η : 𝓞 K) ^ 2 - η + 1) * hrel) h1).elim
    have hT : z ∣ T := by
      have e : T = (T - V) + V := by ring
      rw [e]; exact dvd_add hTV hV
    exact hfin hT hV hW'

/-- **Common-prime support.** For a primitive point of `H`, a prime of `𝓞 K` dividing two of
`ℓ₀ = t − v − 134w`, `X = L₁(η)` and `X̄ = L₁(η²)` divides `κ`, so it lies over a prime of the
discriminant `3κ` (`3 ∣ κ`). -/
theorem common_prime_dvd {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) {z : 𝓞 K} (hz : Prime z)
    (h : (z ∣ ev (η : 𝓞 K) (L1 t v w) ∧ z ∣ (t : 𝓞 K) - v - 134 * w) ∨
      (z ∣ ev (η : 𝓞 K) (L1 t v w) ∧ z ∣ ev ((η : 𝓞 K) ^ 2) (L1 t v w)) ∨
      (z ∣ (t : 𝓞 K) - v - 134 * w ∧ z ∣ ev ((η : 𝓞 K) ^ 2) (L1 t v w))) :
    z ∣ (2228301565440 : 𝓞 K) := by
  by_contra hκ
  have hprod := prod_eq hζ hH
  simp only [ev_L1] at hprod h
  obtain ⟨a, b, c, habc⟩ := primitive_bezout hprim
  have hbez : ∃ a b c : 𝓞 K, a * t + b * v + c * w = 1 := ⟨a, b, c, by exact_mod_cast habc⟩
  obtain ⟨n1, n2, n3⟩ := support_aux hζ hz hκ ⟨742767188480, by norm_num⟩ hprod hbez
  rcases h with h | h | h
  · exact n1 h
  · exact n2 h
  · exact n3 h

/-! ### The cube part -/

/-- **Valuations away from `3κ`.** `X = L₁(η)` is a product of powers of the ten primes over
`κ` and of a unit times a cube. Equivalently `v_q(X) ≡ 0 (mod 3)` for every prime `q ∤ 3κ`. -/
theorem cube_part {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) (hw : w ≠ 0) :
    ∃ (n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ : ℕ) (u : (𝓞 K)ˣ) (d : 𝓞 K),
      ev (η : 𝓞 K) (L1 t v w) = 2 ^ n₁ * 5 ^ n₂ * 113 ^ n₃ * ((η : 𝓞 K) - 1) ^ n₄ *
        (ev (η : 𝓞 K) (5, 3) ^ n₅ * ev (η : 𝓞 K) (zconj (5, 3)) ^ n₆) *
        (ev (η : 𝓞 K) (9, 7) ^ n₇ * ev (η : 𝓞 K) (zconj (9, 7)) ^ n₈) *
        (ev (η : 𝓞 K) (48, 41) ^ n₉ * ev (η : 𝓞 K) (zconj (48, 41)) ^ n₁₀) * (d ^ 3 * u) := by
  have hprod := prod_eq hζ hH
  set X := ev (η : 𝓞 K) (L1 t v w) with hXdef
  set Y := ev ((η : 𝓞 K) ^ 2) (L1 t v w) with hYdef
  set A : 𝓞 K := (t : 𝓞 K) - v - 134 * w with hAdef
  have hκ0 : (2228301565440 : 𝓞 K) ≠ 0 := by norm_num
  have hW0 : (w : 𝓞 K) ≠ 0 := by exact_mod_cast hw
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hprod
    exact mul_ne_zero hκ0 (pow_ne_zero 3 hW0) hprod.symm
  -- remove the ten prime factors of `κ`
  have nu : ∀ x : ℤ × ℤ, (znorm x).natAbs.Prime → ¬ IsUnit (ev (η : 𝓞 K) x) := fun x hx =>
    (irreducible_of_znorm hζ hx).not_isUnit
  obtain ⟨n₁, G₁, h₁, e₁⟩ := WfDvdMonoid.max_power_factor' hX0
    (by simpa using (irreducible_inert hζ Nat.prime_two (by norm_num)).not_isUnit :
      ¬ IsUnit (2 : 𝓞 K))
  have g₁ : G₁ ≠ 0 := by rintro rfl; exact hX0 (by rw [e₁, mul_zero])
  obtain ⟨n₂, G₂, h₂, e₂⟩ := WfDvdMonoid.max_power_factor' g₁
    (by simpa using (irreducible_inert hζ (p := 5) (by norm_num) (by norm_num)).not_isUnit :
      ¬ IsUnit (5 : 𝓞 K))
  have g₂ : G₂ ≠ 0 := by rintro rfl; exact g₁ (by rw [e₂, mul_zero])
  obtain ⟨n₃, G₃, h₃, e₃⟩ := WfDvdMonoid.max_power_factor' g₂
    (by simpa using (irreducible_inert hζ (p := 113) (by norm_num) (by norm_num)).not_isUnit :
      ¬ IsUnit (113 : 𝓞 K))
  have g₃ : G₃ ≠ 0 := by rintro rfl; exact g₂ (by rw [e₃, mul_zero])
  obtain ⟨n₄, G₄, h₄, e₄⟩ := WfDvdMonoid.max_power_factor' g₃ (lam_irreducible hζ).not_isUnit
  have g₄ : G₄ ≠ 0 := by rintro rfl; exact g₃ (by rw [e₄, mul_zero])
  obtain ⟨n₅, G₅, h₅, e₅⟩ := WfDvdMonoid.max_power_factor' g₄
    (nu (5, 3) (by norm_num [znorm]))
  have g₅ : G₅ ≠ 0 := by rintro rfl; exact g₄ (by rw [e₅, mul_zero])
  obtain ⟨n₆, G₆, h₆, e₆⟩ := WfDvdMonoid.max_power_factor' g₅
    (nu (zconj (5, 3)) (by norm_num [znorm, zconj]))
  have g₆ : G₆ ≠ 0 := by rintro rfl; exact g₅ (by rw [e₆, mul_zero])
  obtain ⟨n₇, G₇, h₇, e₇⟩ := WfDvdMonoid.max_power_factor' g₆
    (nu (9, 7) (by norm_num [znorm]))
  have g₇ : G₇ ≠ 0 := by rintro rfl; exact g₆ (by rw [e₇, mul_zero])
  obtain ⟨n₈, G₈, h₈, e₈⟩ := WfDvdMonoid.max_power_factor' g₇
    (nu (zconj (9, 7)) (by norm_num [znorm, zconj]))
  have g₈ : G₈ ≠ 0 := by rintro rfl; exact g₇ (by rw [e₈, mul_zero])
  obtain ⟨n₉, G₉, h₉, e₉⟩ := WfDvdMonoid.max_power_factor' g₈
    (nu (48, 41) (by norm_num [znorm]))
  have g₉ : G₉ ≠ 0 := by rintro rfl; exact g₈ (by rw [e₉, mul_zero])
  obtain ⟨n₁₀, G, h₁₀, e₁₀⟩ := WfDvdMonoid.max_power_factor' g₉
    (nu (zconj (48, 41)) (by norm_num [znorm, zconj]))
  have hG : G ≠ 0 := by rintro rfl; exact g₉ (by rw [e₁₀, mul_zero])
  -- `G` divides every intermediate quotient
  have c₉ : G ∣ G₉ := Dvd.intro_left _ e₁₀.symm
  have c₈ : G ∣ G₈ := c₉.trans (Dvd.intro_left _ e₉.symm)
  have c₇ : G ∣ G₇ := c₈.trans (Dvd.intro_left _ e₈.symm)
  have c₆ : G ∣ G₆ := c₇.trans (Dvd.intro_left _ e₇.symm)
  have c₅ : G ∣ G₅ := c₆.trans (Dvd.intro_left _ e₆.symm)
  have c₄ : G ∣ G₄ := c₅.trans (Dvd.intro_left _ e₅.symm)
  have c₃ : G ∣ G₃ := c₄.trans (Dvd.intro_left _ e₄.symm)
  have c₂ : G ∣ G₂ := c₃.trans (Dvd.intro_left _ e₃.symm)
  have c₁ : G ∣ G₁ := c₂.trans (Dvd.intro_left _ e₂.symm)
  have c₀ : G ∣ X := c₁.trans (Dvd.intro_left _ e₁.symm)
  obtain ⟨B, hBdef⟩ : ∃ B : 𝓞 K, B = 2 ^ n₁ * 5 ^ n₂ * 113 ^ n₃ * ((η : 𝓞 K) - 1) ^ n₄ *
      (ev (η : 𝓞 K) (5, 3) ^ n₅ * ev (η : 𝓞 K) (zconj (5, 3)) ^ n₆) *
      (ev (η : 𝓞 K) (9, 7) ^ n₇ * ev (η : 𝓞 K) (zconj (9, 7)) ^ n₈) *
      (ev (η : 𝓞 K) (48, 41) ^ n₉ * ev (η : 𝓞 K) (zconj (48, 41)) ^ n₁₀) := ⟨_, rfl⟩
  have hXB : X = B * G := by
    rw [hBdef, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀]; ring
  -- coprimality of `G` with everything else in `ℓ₀ X X̄ κ² = (κ w)³`
  have cκ : IsCoprime G (2228301565440 : 𝓞 K) :=
    isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG =>
      not_dvd_kappa hζ hz hzG (fun h => h₁ (h.trans c₁)) (fun h => h₂ (h.trans c₂))
        (fun h => h₃ (h.trans c₃)) (fun h => h₄ (h.trans c₄)) (fun h => h₅ (h.trans c₅))
        (fun h => h₆ (h.trans c₆)) (fun h => h₇ (h.trans c₇)) (fun h => h₈ (h.trans c₈))
        (fun h => h₉ (h.trans c₉)) h₁₀
  have noκ : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ 2228301565440 := fun z hz hzG hzκ =>
    hz.not_isUnit (cκ.isUnit_of_dvd' hzG hzκ)
  have cA : IsCoprime G A := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzA =>
    noκ z hz hzG (common_prime_dvd hζ hprim hH hz (Or.inl ⟨hzG.trans c₀, hzA⟩))
  have cY : IsCoprime G Y := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzY =>
    noκ z hz hzG (common_prime_dvd hζ hprim hH hz (Or.inr (Or.inl ⟨hzG.trans c₀, hzY⟩)))
  have cb : ∀ b : 𝓞 K, b ∣ 2228301565440 → ∀ n : ℕ, IsCoprime G (b ^ n) := fun b hb _ =>
    (cκ.of_isCoprime_of_dvd_right hb).pow_right
  obtain ⟨b2, b5, b113, bl, bP1, bQ1, bP2, bQ2, bP3, bQ3⟩ := bad_dvd hζ
  have cB : IsCoprime G B := by
    rw [hBdef]
    exact ((((((cb _ b2 n₁).mul_right (cb _ b5 n₂)).mul_right (cb _ b113 n₃)).mul_right
      (cb _ bl n₄)).mul_right ((cb _ bP1 n₅).mul_right (cb _ bQ1 n₆))).mul_right
      ((cb _ bP2 n₇).mul_right (cb _ bQ2 n₈))).mul_right ((cb _ bP3 n₉).mul_right (cb _ bQ3 n₁₀))
  have hcube : G * (A * Y * B * (2228301565440 : 𝓞 K) ^ 2) =
      ((2228301565440 : 𝓞 K) * w) ^ 3 := by
    rw [hXB] at hprod
    linear_combination (2228301565440 : 𝓞 K) ^ 2 * hprod
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow'
    (((cA.mul_right cY).mul_right cB).mul_right cκ.pow_right) hcube
  refine ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, u, d, ?_⟩
  rw [hXB, hBdef, hd]

/-! ### Reduction of the exponents -/

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma ev_zpowζ (k : Fin 3) : ev (η : 𝓞 K) (zpowζ k) = η ^ (k : ℕ) := by
  fin_cases k <;> simp [zpowζ, ev]
  linear_combination -(eta_rel hζ)

lemma ev_eRep (k : Fin 3) (a c d : Fin 5) (j : Fin 2) :
    ev (η : 𝓞 K) (eRep k a c d j) = η ^ (k : ℕ) * (ev η (rep (5, 3) a) *
      (ev η (rep (9, 7) c) * (ev η (rep (48, 41) d) * ev η (sqrt3pow j)))) := by
  simp only [eRep, ev_zmul (eta_rel hζ), ev_zpowζ hζ]

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma ev_rep (π : ℤ × ℤ) :
    ev (η : 𝓞 K) (rep π 0) = 1 ∧ ev (η : 𝓞 K) (rep π 1) = ev η π ∧
      ev (η : 𝓞 K) (rep π 2) = ev η π ^ 2 ∧ ev (η : 𝓞 K) (rep π 3) = ev η (zconj π) ∧
      ev (η : 𝓞 K) (rep π 4) = ev η (zconj π) ^ 2 := by
  refine ⟨by simp [rep, ev], rfl, ?_, rfl, ?_⟩
  · show ev (η : 𝓞 K) (zmul π π) = _; rw [ev_zmul (eta_rel hζ), sq]
  · show ev (η : 𝓞 K) (zmul (zconj π) (zconj π)) = _; rw [ev_zmul (eta_rel hζ), sq]

/-- `π^a π̄^b = N(π)^m ρ g³` with `ρ ∈ {1, π, π², π̄, π̄²}`. -/
lemma split_pow (π : ℤ × ℤ) (a b : ℕ) :
    ∃ (m : ℕ) (i : Fin 5) (g : 𝓞 K),
      ev (η : 𝓞 K) π ^ a * ev η (zconj π) ^ b = (znorm π : 𝓞 K) ^ m * ev η (rep π i) * g ^ 3 := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := ev_rep hζ π
  have hPQ := ev_mul_conj hζ π
  generalize ev (η : 𝓞 K) π = P at *
  generalize ev (η : 𝓞 K) (zconj π) = Q at *
  generalize (znorm π : 𝓞 K) = n at *
  have key : P ^ a * Q ^ b = P ^ (a % 3) * Q ^ (b % 3) * (P ^ (a / 3) * Q ^ (b / 3)) ^ 3 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    conv_lhs => rw [← Nat.mod_add_div a 3, ← Nat.mod_add_div b 3]
    rw [pow_add, pow_add]
    ring
  rw [key]
  have ha3 : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hb3 : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize P ^ (a / 3) * Q ^ (b / 3) = g
  generalize a % 3 = a0 at ha3 ⊢
  generalize b % 3 = b0 at hb3 ⊢
  interval_cases a0 <;> interval_cases b0
  · exact ⟨0, 0, g, by rw [r0]; ring⟩
  · exact ⟨0, 3, g, by rw [r3]; ring⟩
  · exact ⟨0, 4, g, by rw [r4]; ring⟩
  · exact ⟨0, 1, g, by rw [r1]; ring⟩
  · exact ⟨1, 0, g, by rw [r0, ← hPQ]; ring⟩
  · exact ⟨1, 3, g, by rw [r3, ← hPQ]; ring⟩
  · exact ⟨0, 2, g, by rw [r2]; ring⟩
  · exact ⟨1, 1, g, by rw [r1, ← hPQ]; ring⟩
  · exact ⟨2, 0, g, by rw [r0, ← hPQ]; ring⟩

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- `λ^n = s η^k (√−3)^j g³`, from `λ = −η²√−3` and `λ² = −3η`. -/
lemma lam_pow (n : ℕ) : ∃ (s : ℤ) (k : ℕ) (j : Fin 2) (g : 𝓞 K),
    ((η : 𝓞 K) - 1) ^ n = s * η ^ k * ev (η : 𝓞 K) (sqrt3pow j) * g ^ 3 := by
  have key : ((η : 𝓞 K) - 1) ^ n =
      ((η : 𝓞 K) - 1) ^ (n % 3) * (((η : 𝓞 K) - 1) ^ (n / 3)) ^ 3 := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div']
  rw [key]
  have e0 : ev (η : 𝓞 K) (sqrt3pow 0) = 1 := by simp [sqrt3pow, ev]
  have e1 : ev (η : 𝓞 K) (sqrt3pow 1) = 1 + 2 * η := by simp [sqrt3pow, ev]
  have hr : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize ((η : 𝓞 K) - 1) ^ (n / 3) = g
  generalize n % 3 = r at hr ⊢
  interval_cases r
  · exact ⟨1, 0, 0, g, by rw [e0]; push_cast; ring⟩
  · exact ⟨-1, 2, 1, g, by
      rw [e1]; push_cast; linear_combination g ^ 3 * eta_rel hζ + 2 * g ^ 3 * eta_cube hζ⟩
  · exact ⟨-3, 1, 0, g, by rw [e0]; push_cast; linear_combination g ^ 3 * eta_rel hζ⟩

/-- Units are `±η^k`. -/
lemma unit_form (u : (𝓞 K)ˣ) : ∃ (s : ℤ) (k : ℕ), (u : 𝓞 K) = s * η ^ k := by
  have h := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  fin_cases h
  · exact ⟨1, 0, by simp⟩
  · exact ⟨-1, 0, by simp⟩
  · exact ⟨1, 1, by simp⟩
  · exact ⟨-1, 1, by simp⟩
  · exact ⟨1, 2, by simp⟩
  · exact ⟨-1, 2, by simp⟩

include hζ in
/-- `DualClass` for a fixed `ℚ(ζ₃)`. -/
theorem dualClass_aux {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) (hw : w ≠ 0) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (k : Fin 3) (a c d : Fin 5) (j : Fin 2),
      L1 t v w = zsmul s (zmul (eRep k a c d j) (zcube γ)) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, u, e, he⟩ := cube_part hζ hprim hH hw
  obtain ⟨sl, kl, j, gl, hl⟩ := lam_pow hζ n₄
  obtain ⟨m₁, a, g₁, h₁⟩ := split_pow hζ (5, 3) n₅ n₆
  obtain ⟨m₂, c, g₂, h₂⟩ := split_pow hζ (9, 7) n₇ n₈
  obtain ⟨m₃, d, g₃, h₃⟩ := split_pow hζ (48, 41) n₉ n₁₀
  obtain ⟨su, ku, hu⟩ := unit_form hζ u
  obtain ⟨γ, hγ⟩ := ev_surj hζ (gl * g₁ * g₂ * g₃ * e)
  obtain ⟨z1, z2, z3⟩ := znorm_casts (K := K)
  refine ⟨2 ^ n₁ * 5 ^ n₂ * 113 ^ n₃ * sl * 19 ^ m₁ * 67 ^ m₂ * 2017 ^ m₃ * su, γ,
    ⟨(kl + ku) % 3, Nat.mod_lt _ (by norm_num)⟩, a, c, d, j, ev_inj hζ ?_⟩
  have hk : (η : 𝓞 K) ^ ((kl + ku) % 3) = η ^ kl * η ^ ku := by
    rw [← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (kl + ku) 3, pow_add, pow_mul, eta_cube hζ, one_pow,
      mul_one]
  rw [ev_zsmul, ev_zmul (eta_rel hζ), ev_zcube (eta_rel hζ), hγ, ev_eRep hζ, he, hl, h₁, h₂, h₃,
    hu, z1, z2, z3]
  rw [hk]
  push_cast
  ring

end Eisenstein

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **`DualClass` holds.** -/
theorem dualClass : DualClass := fun _ _ _ hprim hH hw =>
  dualClass_aux (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hprim hH hw

/-- **`DualDescent` holds**: `L₁ = s (√−3)^j γ³` for every primitive point of `H` with `w ≠ 0`,
i.e. every such point lies in `φ(E(ℚ))`. Termination is `RectangleQuotientRankTermination`. -/
theorem dualDescent : DualDescent := dualDescent_of_dualClass dualClass

end OMA.SemiMagicCubes.RectangleQuotientRankFactorization

#print axioms OMA.SemiMagicCubes.RectangleQuotientRankFactorization.common_prime_dvd
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankFactorization.cube_part
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankFactorization.dualClass
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankFactorization.dualDescent
