import SuppliedSecondDescentDual
import RectangleQuotientRankFactorization

/-!
# Unique factorization for the dual class of the 19/5 descent

Proves `SuppliedSecondDescentDual.DualClass` in `𝓞 K`, `K = ℚ(ζ₃)`, exactly as
`RectangleQuotientRankFactorization` does for 64477/67, whose generic Eisenstein lemmas are reused
(`coords`, `ev_inj`, `irreducible_of_znorm`, `irreducible_inert`, `split_pow`, `lam_pow`,
`unit_form`, ...). Here `κ = 13440 = 2⁷·3·5·7 = −η²·2⁷·5·λ²·π π̄` with `π = 3 + 2η` of norm 7:
five prime factors.

* `common_prime_dvd`: for a primitive point of `H₂`, a prime dividing two of `ℓ₀ = t − v − 10w`,
  `X = L₁(η)`, `X̄ = L₁(η²)` divides `κ`.
* `cube_part`: `X = 2^n₁ 5^n₂ λ^n₃ π^n₄ π̄^n₅ · d³ u`.
* `dualClass : DualClass`, `dualDescent : DualDescent`.
-/

namespace OMA.SemiMagicCubes.SuppliedSecondDescentFactorization

open RectangleQuotientRankDual (zmul zcube zsmul znorm zconj ev zpowζ rep sqrt3pow ev_zmul
  ev_zcube ev_zsmul ev_norm Primitive)
open RectangleQuotientRankFactorization (eta_rel eta_cube ev_surj ev_inj ev_mul_conj
  irreducible_of_znorm irreducible_inert lam_irreducible primitive_bezout ev_zpowζ split_pow
  lam_pow unit_form)
open SuppliedSecondDescentDual NumberField

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

section Eisenstein

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma znorm_cast : ((znorm (3, 2) : ℤ) : 𝓞 K) = 7 := by
  simp only [znorm]; norm_num

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- `κ = −η² · 2⁷·5·λ²·(π π̄)`. -/
lemma kappa_eq : (13440 : 𝓞 K) = -((η : 𝓞 K) ^ 2) * (2 ^ 7 * 5 * ((η : 𝓞 K) - 1) ^ 2 *
    (ev (η : 𝓞 K) (3, 2) * ev η (zconj (3, 2)))) := by
  rw [ev_mul_conj hζ, znorm_cast]
  linear_combination 4480 * ((η : 𝓞 K) ^ 2 - 3 * η + 3) * eta_rel hζ

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- Each of the five prime factors divides `κ`. -/
lemma bad_dvd : (2 : 𝓞 K) ∣ 13440 ∧ (5 : 𝓞 K) ∣ 13440 ∧ ((η : 𝓞 K) - 1) ∣ 13440 ∧
    ev (η : 𝓞 K) (3, 2) ∣ 13440 ∧ ev (η : 𝓞 K) (zconj (3, 2)) ∣ 13440 := by
  have m := ev_mul_conj hζ
  refine ⟨⟨6720, by norm_num⟩, ⟨2688, by norm_num⟩,
    ⟨-((η : 𝓞 K) ^ 2) * (η - 1) * 4480, by
      linear_combination 4480 * ((η : 𝓞 K) ^ 2 - 3 * η + 3) * eta_rel hζ⟩,
    ⟨ev η (zconj (3, 2)) * 1920, by rw [← mul_assoc, m, znorm_cast]; norm_num⟩,
    ⟨ev η (3, 2) * 1920, by
      rw [← mul_assoc, mul_comm (ev (η : 𝓞 K) (zconj (3, 2))), m, znorm_cast]; norm_num⟩⟩

/-- If none of the five prime factors of `κ` divides `G`, no prime divisor of `G` divides `κ`. -/
lemma not_dvd_kappa {z G : 𝓞 K} (hz : Prime z) (hzG : z ∣ G) (n2 : ¬ (2 : 𝓞 K) ∣ G)
    (n5 : ¬ (5 : 𝓞 K) ∣ G) (nl : ¬ ((η : 𝓞 K) - 1) ∣ G)
    (nP : ¬ ev (η : 𝓞 K) (3, 2) ∣ G) (nQ : ¬ ev (η : 𝓞 K) (zconj (3, 2)) ∣ G) :
    ¬ z ∣ (13440 : 𝓞 K) := by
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
  rcases hz.dvd_or_dvd h with h | h
  · exact hz.not_isUnit (isUnit_of_dvd_unit h hu)
  rcases hz.dvd_or_dvd h with h | h
  · rcases hz.dvd_or_dvd h with h | h
    · rcases hz.dvd_or_dvd h with h | h
      · exact key _ i2 n2 (hz.dvd_of_dvd_pow h)
      · exact key _ i5 n5 h
    · exact key _ (lam_irreducible hζ) nl (hz.dvd_of_dvd_pow h)
  · rcases hz.dvd_or_dvd h with h | h
    · exact key _ (irreducible_of_znorm hζ (by norm_num [znorm])) nP h
    · exact key _ (irreducible_of_znorm hζ (by norm_num [znorm, zconj])) nQ h

/-! ### The common-prime support -/

omit [IsCyclotomicExtension {3} ℚ K] in
/-- `ℓ₀ · X · X̄ = κ w³` on `H₂`. -/
lemma prod_eq {t v w : ℤ} (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3) :
    ((t : 𝓞 K) - v - 10 * w) * (ev (η : 𝓞 K) (L1 t v w) * ev ((η : 𝓞 K) ^ 2) (L1 t v w)) =
      13440 * (w : 𝓞 K) ^ 3 := by
  rw [ev_norm (eta_rel hζ)]
  have h : (t - v - 10 * w) * znorm (L1 t v w) = 13440 * w ^ 3 := by
    linear_combination norm_L1 t v w + hH
  exact_mod_cast h

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- The support argument for arbitrary `T, V, W`. -/
lemma support_aux {T V W κ z : 𝓞 K} (hz : Prime z) (hκ : ¬ z ∣ κ) (h3 : (3 : 𝓞 K) ∣ κ)
    (hprod : (T - V - 10 * W) * (((V - 10 * W) + (T + V) * η) *
      ((V - 10 * W) + (T + V) * η ^ 2)) = κ * W ^ 3)
    (hbez : ∃ a b c : 𝓞 K, a * T + b * V + c * W = 1) :
    ¬ (z ∣ (V - 10 * W) + (T + V) * η ∧ z ∣ T - V - 10 * W) ∧
    ¬ (z ∣ (V - 10 * W) + (T + V) * η ∧ z ∣ (V - 10 * W) + (T + V) * η ^ 2) ∧
    ¬ (z ∣ T - V - 10 * W ∧ z ∣ (V - 10 * W) + (T + V) * η ^ 2) := by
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
      have e : T - V = (T - V - 10 * W) + 10 * W := by ring
      rw [e]; exact dvd_add hA (hW'.mul_left _)
    have hV : z ∣ V := by
      have e : V * (1 + 2 * η) = ((V - 10 * W) + (T + V) * η) - (T - V - 10 * W) * η +
          10 * W * (1 - η) := by ring
      have h1 : z ∣ V * (1 + 2 * η) := by
        rw [e]; exact dvd_add (dvd_sub hX (hA.mul_right _)) ((hW'.mul_left _).mul_right _)
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination 4 * hrel) h1).elim
    have hT : z ∣ T := by
      have e : T = (T - V) + V := by ring
      rw [e]; exact dvd_add hTV hV
    exact hfin hT hV hW'
  · have hW' := hW _ hX ⟨(T - V - 10 * W) * ((V - 10 * W) + (T + V) * η ^ 2), by
      rw [← hprod]; ring⟩
    have hS : z ∣ T + V := by
      have e : (T + V) * (η - η ^ 2) =
          ((V - 10 * W) + (T + V) * η) - ((V - 10 * W) + (T + V) * η ^ 2) := by ring
      have h1 : z ∣ (T + V) * (η - η ^ 2) := by rw [e]; exact dvd_sub hX hY
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination ((η : 𝓞 K) ^ 2 - 3 * η + 3) * hrel) h1).elim
    have hV : z ∣ V := by
      have e : V = ((V - 10 * W) + (T + V) * η) + 10 * W - (T + V) * η := by ring
      rw [e]; exact dvd_sub (dvd_add hX (hW'.mul_left _)) (hS.mul_right _)
    have hT : z ∣ T := by
      have e : T = (T + V) - V := by ring
      rw [e]; exact dvd_sub hS hV
    exact hfin hT hV hW'
  · have hW' := hW _ hA ⟨_, hprod.symm⟩
    have hTV : z ∣ T - V := by
      have e : T - V = (T - V - 10 * W) + 10 * W := by ring
      rw [e]; exact dvd_add hA (hW'.mul_left _)
    have hV : z ∣ V := by
      have e : V * (1 + 2 * η ^ 2) = ((V - 10 * W) + (T + V) * η ^ 2) -
          (T - V - 10 * W) * η ^ 2 + 10 * W * (1 - η ^ 2) := by ring
      have h1 : z ∣ V * (1 + 2 * η ^ 2) := by
        rw [e]; exact dvd_add (dvd_sub hY (hA.mul_right _)) ((hW'.mul_left _).mul_right _)
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination 4 * ((η : 𝓞 K) ^ 2 - η + 1) * hrel) h1).elim
    have hT : z ∣ T := by
      have e : T = (T - V) + V := by ring
      rw [e]; exact dvd_add hTV hV
    exact hfin hT hV hW'

omit [IsCyclotomicExtension {3} ℚ K] in
/-- **Common-prime support.** For a primitive point of `H₂`, a prime of `𝓞 K` dividing two of
`ℓ₀ = t − v − 10w`, `X = L₁(η)` and `X̄ = L₁(η²)` divides `κ` (so it lies over `3κ`). -/
theorem common_prime_dvd {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3) {z : 𝓞 K} (hz : Prime z)
    (h : (z ∣ ev (η : 𝓞 K) (L1 t v w) ∧ z ∣ (t : 𝓞 K) - v - 10 * w) ∨
      (z ∣ ev (η : 𝓞 K) (L1 t v w) ∧ z ∣ ev ((η : 𝓞 K) ^ 2) (L1 t v w)) ∨
      (z ∣ (t : 𝓞 K) - v - 10 * w ∧ z ∣ ev ((η : 𝓞 K) ^ 2) (L1 t v w))) :
    z ∣ (13440 : 𝓞 K) := by
  by_contra hκ
  have hprod := prod_eq hζ hH
  simp only [ev_L1] at hprod h
  obtain ⟨a, b, c, habc⟩ := primitive_bezout hprim
  have hbez : ∃ a b c : 𝓞 K, a * t + b * v + c * w = 1 := ⟨a, b, c, by exact_mod_cast habc⟩
  obtain ⟨n1, n2, n3⟩ := support_aux hζ hz hκ ⟨4480, by norm_num⟩ hprod hbez
  rcases h with h | h | h
  · exact n1 h
  · exact n2 h
  · exact n3 h

/-! ### The cube part -/

/-- `X = L₁(η)` is a product of powers of the five primes over `κ` and of a unit times a cube:
`v_q(X) ≡ 0 (mod 3)` for every prime `q ∤ 3κ`. -/
theorem cube_part {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3) (hw : w ≠ 0) :
    ∃ (n₁ n₂ n₃ n₄ n₅ : ℕ) (u : (𝓞 K)ˣ) (d : 𝓞 K),
      ev (η : 𝓞 K) (L1 t v w) = 2 ^ n₁ * 5 ^ n₂ * ((η : 𝓞 K) - 1) ^ n₃ *
        (ev (η : 𝓞 K) (3, 2) ^ n₄ * ev (η : 𝓞 K) (zconj (3, 2)) ^ n₅) * (d ^ 3 * u) := by
  have hprod := prod_eq hζ hH
  set X := ev (η : 𝓞 K) (L1 t v w) with hXdef
  set Y := ev ((η : 𝓞 K) ^ 2) (L1 t v w) with hYdef
  set A : 𝓞 K := (t : 𝓞 K) - v - 10 * w with hAdef
  have hκ0 : (13440 : 𝓞 K) ≠ 0 := by norm_num
  have hW0 : (w : 𝓞 K) ≠ 0 := by exact_mod_cast hw
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hprod
    exact mul_ne_zero hκ0 (pow_ne_zero 3 hW0) hprod.symm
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
  obtain ⟨n₃, G₃, h₃, e₃⟩ := WfDvdMonoid.max_power_factor' g₂ (lam_irreducible hζ).not_isUnit
  have g₃ : G₃ ≠ 0 := by rintro rfl; exact g₂ (by rw [e₃, mul_zero])
  obtain ⟨n₄, G₄, h₄, e₄⟩ := WfDvdMonoid.max_power_factor' g₃
    (nu (3, 2) (by norm_num [znorm]))
  have g₄ : G₄ ≠ 0 := by rintro rfl; exact g₃ (by rw [e₄, mul_zero])
  obtain ⟨n₅, G, h₅, e₅⟩ := WfDvdMonoid.max_power_factor' g₄
    (nu (zconj (3, 2)) (by norm_num [znorm, zconj]))
  have hG : G ≠ 0 := by rintro rfl; exact g₄ (by rw [e₅, mul_zero])
  have c₄ : G ∣ G₄ := Dvd.intro_left _ e₅.symm
  have c₃ : G ∣ G₃ := c₄.trans (Dvd.intro_left _ e₄.symm)
  have c₂ : G ∣ G₂ := c₃.trans (Dvd.intro_left _ e₃.symm)
  have c₁ : G ∣ G₁ := c₂.trans (Dvd.intro_left _ e₂.symm)
  have c₀ : G ∣ X := c₁.trans (Dvd.intro_left _ e₁.symm)
  obtain ⟨B, hBdef⟩ : ∃ B : 𝓞 K, B = 2 ^ n₁ * 5 ^ n₂ * ((η : 𝓞 K) - 1) ^ n₃ *
      (ev (η : 𝓞 K) (3, 2) ^ n₄ * ev (η : 𝓞 K) (zconj (3, 2)) ^ n₅) := ⟨_, rfl⟩
  have hXB : X = B * G := by
    rw [hBdef, e₁, e₂, e₃, e₄, e₅]; ring
  have cκ : IsCoprime G (13440 : 𝓞 K) :=
    isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG =>
      not_dvd_kappa hζ hz hzG (fun h => h₁ (h.trans c₁)) (fun h => h₂ (h.trans c₂))
        (fun h => h₃ (h.trans c₃)) (fun h => h₄ (h.trans c₄)) h₅
  have noκ : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ 13440 := fun z hz hzG hzκ =>
    hz.not_isUnit (cκ.isUnit_of_dvd' hzG hzκ)
  have cA : IsCoprime G A := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzA =>
    noκ z hz hzG (common_prime_dvd hζ hprim hH hz (Or.inl ⟨hzG.trans c₀, hzA⟩))
  have cY : IsCoprime G Y := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzY =>
    noκ z hz hzG (common_prime_dvd hζ hprim hH hz (Or.inr (Or.inl ⟨hzG.trans c₀, hzY⟩)))
  have cb : ∀ b : 𝓞 K, b ∣ 13440 → ∀ n : ℕ, IsCoprime G (b ^ n) := fun b hb _ =>
    (cκ.of_isCoprime_of_dvd_right hb).pow_right
  obtain ⟨b2, b5, bl, bP, bQ⟩ := bad_dvd hζ
  have cB : IsCoprime G B := by
    rw [hBdef]
    exact (((cb _ b2 n₁).mul_right (cb _ b5 n₂)).mul_right (cb _ bl n₃)).mul_right
      ((cb _ bP n₄).mul_right (cb _ bQ n₅))
  have hcube : G * (A * Y * B * (13440 : 𝓞 K) ^ 2) = ((13440 : 𝓞 K) * w) ^ 3 := by
    rw [hXB] at hprod
    linear_combination (13440 : 𝓞 K) ^ 2 * hprod
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow'
    (((cA.mul_right cY).mul_right cB).mul_right cκ.pow_right) hcube
  refine ⟨n₁, n₂, n₃, n₄, n₅, u, d, ?_⟩
  rw [hXB, hBdef, hd]

/-! ### Reduction of the exponents -/

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma ev_eRep (k : Fin 3) (a : Fin 5) (j : Fin 2) :
    ev (η : 𝓞 K) (eRep k a j) = η ^ (k : ℕ) * (ev η (rep (3, 2) a) * ev η (sqrt3pow j)) := by
  simp only [eRep, ev_zmul (eta_rel hζ), ev_zpowζ hζ]

include hζ in
/-- `DualClass` for a fixed `ℚ(ζ₃)`. -/
theorem dualClass_aux {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3) (hw : w ≠ 0) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (k : Fin 3) (a : Fin 5) (j : Fin 2),
      L1 t v w = zsmul s (zmul (eRep k a j) (zcube γ)) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, u, e, he⟩ := cube_part hζ hprim hH hw
  obtain ⟨sl, kl, j, gl, hl⟩ := lam_pow hζ n₃
  obtain ⟨m, a, g, hg⟩ := split_pow hζ (3, 2) n₄ n₅
  obtain ⟨su, ku, hu⟩ := unit_form hζ u
  obtain ⟨γ, hγ⟩ := ev_surj hζ (gl * g * e)
  refine ⟨2 ^ n₁ * 5 ^ n₂ * sl * 7 ^ m * su, γ, ⟨(kl + ku) % 3, Nat.mod_lt _ (by norm_num)⟩, a,
    j, ev_inj hζ ?_⟩
  have hk : (η : 𝓞 K) ^ ((kl + ku) % 3) = η ^ kl * η ^ ku := by
    rw [← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (kl + ku) 3, pow_add, pow_mul, eta_cube hζ, one_pow,
      mul_one]
  rw [ev_zsmul, ev_zmul (eta_rel hζ), ev_zcube (eta_rel hζ), hγ, ev_eRep hζ, he, hl, hg, hu,
    znorm_cast]
  rw [hk]
  push_cast
  ring

end Eisenstein

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **`DualClass` holds for 19/5.** -/
theorem dualClass : DualClass := fun _ _ _ hprim hH hw =>
  dualClass_aux (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hprim hH hw

/-- **`DualDescent` holds for 19/5**: `L₁ = s (√−3)^j γ³` for every primitive point of `H₂` with
`w ≠ 0`. -/
theorem dualDescent : DualDescent := dualDescent_of_dualClass dualClass

end OMA.SemiMagicCubes.SuppliedSecondDescentFactorization

#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentFactorization.common_prime_dvd
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentFactorization.cube_part
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentFactorization.dualClass
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentFactorization.dualDescent
