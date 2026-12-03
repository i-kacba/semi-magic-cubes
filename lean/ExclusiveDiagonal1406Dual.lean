import ExclusiveDiagonalSelmer

/-! Eisenstein factorization on `a³ − b³ = 11248 w³`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406Dual

open RectangleQuotientRankDual NumberField ExclusiveDiagonalPhi ExclusiveDiagonalSelmer

/-- The primes above 19 and 37, as pairs `x₁ + x₂η`. -/
def p19 : ℤ × ℤ := (-3, 2)
def p19b : ℤ × ℤ := (-5, -2)
def p37 : ℤ × ℤ := (-4, 3)
def p37b : ℤ × ℤ := (-7, -3)

/-- `s η^k 2^{n₁} λ^{n₂} π₁₃^{n₃} π̄₁₃^{n₄} π₁₅₁^{n₅} π̄₁₅₁^{n₆} d³` in the pair model. -/
def form6 (s : ℤ) (k n1 n2 n3 n4 n5 n6 : ℕ) (d : ℤ × ℤ) : ℤ × ℤ :=
  zsmul s (zmul (zmul (zmul (zmul (zmul (zmul (zmul (zpw etaP k) (zpw twoP n1)) (zpw lamP n2))
    (zpw p19 n3)) (zpw p19b n4)) (zpw p37 n5)) (zpw p37b n6)) (zcube d))

section Eval

variable {R : Type*} [CommRing R] {z : R}

lemma ev_form6 (hz : z ^ 2 + z + 1 = 0) (s : ℤ) (k n1 n2 n3 n4 n5 n6 : ℕ) (d : ℤ × ℤ) :
    ev z (form6 s k n1 n2 n3 n4 n5 n6 d) =
      s * ((z ^ k * 2 ^ n1 * (z - 1) ^ n2 * ev z p19 ^ n3 * ev z p19b ^ n4 * ev z p37 ^ n5 *
        ev z p37b ^ n6) * ev z d ^ 3) := by
  simp only [form6, ev_zsmul, ev_zmul hz, ev_zpw hz, ev_zcube hz]
  have e1 : ev z etaP = z := by simp [ev, etaP]
  have e2 : ev z twoP = 2 := by simp [ev, twoP]
  have e3 : ev z lamP = z - 1 := by simp [ev, lamP]; ring
  rw [e1, e2, e3]

end Eval

lemma znorm_form6 (s : ℤ) (k n1 n2 n3 n4 n5 n6 : ℕ) (d : ℤ × ℤ) :
    znorm (form6 s k n1 n2 n3 n4 n5 n6 d) =
      s ^ 2 * (4 ^ n1 * 3 ^ n2 * 19 ^ (n3 + n4) * 37 ^ (n5 + n6) * znorm d ^ 3) := by
  simp only [form6, znorm_zsmul, znorm_zmul, znorm_zpw, znorm_zcube]
  have e1 : znorm etaP = 1 := by decide
  have e2 : znorm twoP = 4 := by decide
  have e3 : znorm lamP = 3 := by decide
  have e4 : znorm p19 = 19 := by decide
  have e5 : znorm p19b = 19 := by decide
  have e6 : znorm p37 = 37 := by decide
  have e7 : znorm p37b = 37 := by decide
  rw [e1, e2, e3, e4, e5, e6, e7]
  ring

section Eisenstein

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

omit [IsCyclotomicExtension {3} ℚ K] in
lemma prod_eq11248 {a b w : ℤ} (hH : a ^ 3 - b ^ 3 = 11248 * w ^ 3) :
    ((a : 𝓞 K) - b) * (ev (η : 𝓞 K) (LX a b) * ev ((η : 𝓞 K) ^ 2) (LX a b)) =
      11248 * (w : 𝓞 K) ^ 3 := by
  rw [ev_norm (RectangleQuotientRankFactorization.eta_rel hζ)]
  have h : (a - b) * znorm (LX a b) = 11248 * w ^ 3 := by
    simp only [znorm, LX]; linear_combination hH
  exact_mod_cast h

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- `19 = π₁₃ π̄₁₃`. -/
lemma nineteen_eq : (19 : 𝓞 K) = ev (η : 𝓞 K) p19 * ev (η : 𝓞 K) p19b := by
  simp only [ev, p19, p19b]; push_cast
  linear_combination (4 : 𝓞 K) * RectangleQuotientRankFactorization.eta_rel hζ

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- `37 = π₁₅₁ π̄₁₅₁`. -/
lemma p37_eq : (37 : 𝓞 K) = ev (η : 𝓞 K) p37 * ev (η : 𝓞 K) p37b := by
  simp only [ev, p37, p37b]; push_cast
  linear_combination (9 : 𝓞 K) * RectangleQuotientRankFactorization.eta_rel hζ

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- No prime `z ∤ 2·3·19·37` divides two of `A = T − V`, `X = T − Vη`, `X̄ = T − Vη²`. -/
lemma support11248 {T V W z : 𝓞 K} (hz : Prime z) (h2 : ¬ z ∣ 2) (h3 : ¬ z ∣ 3)
    (h19 : ¬ z ∣ 19) (h37 : ¬ z ∣ 37)
    (hprod : (T - V) * ((T - V * η) * (T - V * η ^ 2)) = 11248 * W ^ 3)
    (hbez : ∃ a b c : 𝓞 K, a * T + b * V + c * W = 1) :
    ¬ (z ∣ T - V * η ∧ z ∣ T - V) ∧ ¬ (z ∣ T - V * η ∧ z ∣ T - V * η ^ 2) ∧
    ¬ (z ∣ T - V ∧ z ∣ T - V * η ^ 2) := by
  obtain ⟨a, b, c, hbez⟩ := hbez
  have h3' := three_eq hζ
  have hκ : ¬ z ∣ 11248 := fun h => by
    rw [show (11248 : 𝓞 K) = 2 ^ 4 * 19 * 37 by norm_num] at h
    rcases hz.dvd_or_dvd h with h | h
    · rcases hz.dvd_or_dvd h with h | h
      · exact h2 (hz.dvd_of_dvd_pow h)
      · exact h19 h
    · exact h37 h
  have hW : ∀ y, z ∣ y → y ∣ 11248 * W ^ 3 → z ∣ W := fun y hy hyk =>
    hz.dvd_of_dvd_pow ((hz.dvd_or_dvd (hy.trans hyk)).resolve_left hκ)
  have hfin : z ∣ T → z ∣ V → z ∣ W → False := fun h1 h2' h3'' =>
    hz.not_isUnit (isUnit_of_dvd_one (by
      rw [← hbez]; exact dvd_add (dvd_add (h1.mul_left a) (h2'.mul_left b)) (h3''.mul_left c)))
  have n1 : ¬ z ∣ 1 - (η : 𝓞 K) := fun h => h3 (by rw [h3']; exact h.mul_right _)
  have n2 : ¬ z ∣ 1 - (η : 𝓞 K) ^ 2 := fun h => h3 (by rw [h3']; exact h.mul_left _)
  refine ⟨fun ⟨hX, hA⟩ => ?_, fun ⟨hX, hY⟩ => ?_, fun ⟨hA, hY⟩ => ?_⟩
  · have hW' := hW _ hA ⟨_, hprod.symm⟩
    have hV : z ∣ V := by
      have h1 : z ∣ V * (1 - η) := by
        have e : V * (1 - η) = (T - V * η) - (T - V) := by ring
        rw [e]; exact dvd_sub hX hA
      exact (hz.dvd_or_dvd h1).resolve_right n1
    exact hfin (by have e : T = (T - V) + V := by ring
                   rw [e]; exact dvd_add hA hV) hV hW'
  · have hW' := hW _ hX ⟨(T - V) * (T - V * η ^ 2), by rw [← hprod]; ring⟩
    have hV : z ∣ V := by
      have h1 : z ∣ V * ((1 - η) - (1 - η ^ 2)) := by
        have e : V * ((1 - η) - (1 - η ^ 2)) = (T - V * η) - (T - V * η ^ 2) := by ring
        rw [e]; exact dvd_sub hX hY
      rcases hz.dvd_or_dvd h1 with h | h
      · exact h
      · exfalso
        apply h3
        have e : (3 : 𝓞 K) = -(((1 - η) - (1 - η ^ 2)) * ((1 - η) - (1 - η ^ 2))) := by
          linear_combination RectangleQuotientRankFactorization.eta_rel hζ +
            ((η : 𝓞 K) - 2) * RectangleQuotientRankFactorization.eta_cube hζ
        rw [e]; exact dvd_neg.mpr (dvd_mul_of_dvd_left h _)
    exact hfin (by have e : T = (T - V * η) + V * η := by ring
                   rw [e]; exact dvd_add hX (hV.mul_right _)) hV hW'
  · have hW' := hW _ hA ⟨_, hprod.symm⟩
    have hV : z ∣ V := by
      have h1 : z ∣ V * (1 - η ^ 2) := by
        have e : V * (1 - η ^ 2) = (T - V * η ^ 2) - (T - V) := by ring
        rw [e]; exact dvd_sub hY hA
      exact (hz.dvd_or_dvd h1).resolve_right n2
    exact hfin (by have e : T = (T - V) + V := by ring
                   rw [e]; exact dvd_add hA hV) hV hW'

/-- **The cube part of `X = a − ηb`.** For a primitive point of `H` with `w ≠ 0`,
`X = 2^{n₁} λ^{n₂} π₁₃^{n₃} π̄₁₃^{n₄} π₁₅₁^{n₅} π̄₁₅₁^{n₆} d³ u` with `u` a unit and `2 ∤ d`. -/
theorem cube_part11248 {a b w : ℤ} (hprim : Primitive a b w)
    (hH : a ^ 3 - b ^ 3 = 11248 * w ^ 3) (hw : w ≠ 0) :
    ∃ (n₁ n₂ n₃ n₄ n₅ n₆ : ℕ) (u : (𝓞 K)ˣ) (d : 𝓞 K), ¬ (2 : 𝓞 K) ∣ d ∧
      ev (η : 𝓞 K) (LX a b) = 2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂ * ev (η : 𝓞 K) p19 ^ n₃ *
        ev (η : 𝓞 K) p19b ^ n₄ * ev (η : 𝓞 K) p37 ^ n₅ * ev (η : 𝓞 K) p37b ^ n₆ *
          (d ^ 3 * u) := by
  have hprod := prod_eq11248 hζ hH
  set X := ev (η : 𝓞 K) (LX a b) with hXdef
  set Y := ev ((η : 𝓞 K) ^ 2) (LX a b) with hYdef
  set A : 𝓞 K := (a : 𝓞 K) - b with hAdef
  set Q1 := ev (η : 𝓞 K) p19
  set Q2 := ev (η : 𝓞 K) p19b
  set Q3 := ev (η : 𝓞 K) p37
  set Q4 := ev (η : 𝓞 K) p37b
  have hW0 : (w : 𝓞 K) ≠ 0 := by exact_mod_cast hw
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hprod
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hW0) hprod.symm
  have i2 : Irreducible (2 : 𝓞 K) := by
    simpa using RectangleQuotientRankFactorization.irreducible_inert hζ Nat.prime_two (by norm_num)
  have il := RectangleQuotientRankFactorization.lam_irreducible hζ
  have iq1 : Irreducible Q1 :=
    RectangleQuotientRankFactorization.irreducible_of_znorm hζ (by norm_num [znorm, p19])
  have iq2 : Irreducible Q2 :=
    RectangleQuotientRankFactorization.irreducible_of_znorm hζ (by norm_num [znorm, p19b])
  have iq3 : Irreducible Q3 :=
    RectangleQuotientRankFactorization.irreducible_of_znorm hζ (by norm_num [znorm, p37])
  have iq4 : Irreducible Q4 :=
    RectangleQuotientRankFactorization.irreducible_of_znorm hζ (by norm_num [znorm, p37b])
  obtain ⟨n₁, G₁, h₁, e₁⟩ := WfDvdMonoid.max_power_factor' hX0 i2.not_isUnit
  have g₁ : G₁ ≠ 0 := by rintro rfl; exact hX0 (by rw [e₁, mul_zero])
  obtain ⟨n₂, G₂, h₂, e₂⟩ := WfDvdMonoid.max_power_factor' g₁ il.not_isUnit
  have g₂ : G₂ ≠ 0 := by rintro rfl; exact g₁ (by rw [e₂, mul_zero])
  obtain ⟨n₃, G₃, h₃, e₃⟩ := WfDvdMonoid.max_power_factor' g₂ iq1.not_isUnit
  have g₃ : G₃ ≠ 0 := by rintro rfl; exact g₂ (by rw [e₃, mul_zero])
  obtain ⟨n₄, G₄, h₄, e₄⟩ := WfDvdMonoid.max_power_factor' g₃ iq2.not_isUnit
  have g₄ : G₄ ≠ 0 := by rintro rfl; exact g₃ (by rw [e₄, mul_zero])
  obtain ⟨n₅, G₅, h₅, e₅⟩ := WfDvdMonoid.max_power_factor' g₄ iq3.not_isUnit
  have g₅ : G₅ ≠ 0 := by rintro rfl; exact g₄ (by rw [e₅, mul_zero])
  obtain ⟨n₆, G, h₆, e₆⟩ := WfDvdMonoid.max_power_factor' g₅ iq4.not_isUnit
  have hG : G ≠ 0 := by rintro rfl; exact g₅ (by rw [e₆, mul_zero])
  have c₅ : G ∣ G₅ := Dvd.intro_left _ e₆.symm
  have c₄ : G ∣ G₄ := c₅.trans (Dvd.intro_left _ e₅.symm)
  have c₃ : G ∣ G₃ := c₄.trans (Dvd.intro_left _ e₄.symm)
  have c₂ : G ∣ G₂ := c₃.trans (Dvd.intro_left _ e₃.symm)
  have c₁ : G ∣ G₁ := c₂.trans (Dvd.intro_left _ e₂.symm)
  have c₀ : G ∣ X := c₁.trans (Dvd.intro_left _ e₁.symm)
  have hXB : X = (2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂ * Q1 ^ n₃ * Q2 ^ n₄ * Q3 ^ n₅ * Q4 ^ n₆) * G := by
    rw [e₁, e₂, e₃, e₄, e₅, e₆]; ring
  have h3l : (3 : 𝓞 K) = -((η : 𝓞 K) ^ 2) * ((η : 𝓞 K) - 1) ^ 2 := by
    linear_combination ((η : 𝓞 K) - 2) * RectangleQuotientRankFactorization.eta_cube hζ +
      RectangleQuotientRankFactorization.eta_rel hζ
  have noBad : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ 2 ∧ ¬ z ∣ 3 ∧ ¬ z ∣ 19 ∧ ¬ z ∣ 37 := by
    intro z hz hzG
    refine ⟨fun h => h₁ ?_, fun h => h₂ ?_, fun h => ?_, fun h => ?_⟩
    · exact (hz.irreducible.associated_of_dvd i2 h).symm.dvd.trans (hzG.trans c₁)
    · rw [h3l] at h
      rcases hz.dvd_or_dvd h with h | h
      · exact absurd (isUnit_of_dvd_unit h (IsUnit.neg (IsUnit.pow 2
          (IsUnit.of_mul_eq_one ((η : 𝓞 K) ^ 2) (by
            linear_combination RectangleQuotientRankFactorization.eta_cube hζ))))) hz.not_isUnit
      · exact (hz.irreducible.associated_of_dvd il (hz.dvd_of_dvd_pow h)).symm.dvd.trans
          (hzG.trans c₂)
    · rw [nineteen_eq hζ] at h
      rcases hz.dvd_or_dvd h with h | h
      · exact h₃ ((hz.irreducible.associated_of_dvd iq1 h).symm.dvd.trans (hzG.trans c₃))
      · exact h₄ ((hz.irreducible.associated_of_dvd iq2 h).symm.dvd.trans (hzG.trans c₄))
    · rw [p37_eq hζ] at h
      rcases hz.dvd_or_dvd h with h | h
      · exact h₅ ((hz.irreducible.associated_of_dvd iq3 h).symm.dvd.trans (hzG.trans c₅))
      · exact h₆ ((hz.irreducible.associated_of_dvd iq4 h).symm.dvd.trans hzG)
  have cop : ∀ y : 𝓞 K, (∀ z : 𝓞 K, Prime z → z ∣ G → z ∣ y → False) → IsCoprime G y :=
    fun y hy => isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzy => hy z hz hzG hzy
  have c2 : IsCoprime G 2 := cop _ fun z hz hzG h => (noBad z hz hzG).1 h
  have c19 : IsCoprime G 19 := cop _ fun z hz hzG h => (noBad z hz hzG).2.2.1 h
  have c37 : IsCoprime G 37 := cop _ fun z hz hzG h => (noBad z hz hzG).2.2.2 h
  have cl : IsCoprime G ((η : 𝓞 K) - 1) := cop _ fun z hz hzG hzl =>
    (noBad z hz hzG).2.1 (hzl.trans ⟨-((η : 𝓞 K) ^ 2) * ((η : 𝓞 K) - 1), by rw [h3l]; ring⟩)
  have cq1 : IsCoprime G Q1 := cop _ fun z hz hzG h =>
    (noBad z hz hzG).2.2.1 (h.trans ⟨Q2, nineteen_eq hζ⟩)
  have cq2 : IsCoprime G Q2 := cop _ fun z hz hzG h =>
    (noBad z hz hzG).2.2.1 (h.trans ⟨Q1, by rw [nineteen_eq hζ]; ring⟩)
  have cq3 : IsCoprime G Q3 := cop _ fun z hz hzG h =>
    (noBad z hz hzG).2.2.2 (h.trans ⟨Q4, p37_eq hζ⟩)
  have cq4 : IsCoprime G Q4 := cop _ fun z hz hzG h =>
    (noBad z hz hzG).2.2.2 (h.trans ⟨Q3, by rw [p37_eq hζ]; ring⟩)
  obtain ⟨α, β, γ, habc⟩ := RectangleQuotientRankFactorization.primitive_bezout hprim
  have hbez : ∃ α β γ : 𝓞 K, α * a + β * b + γ * w = 1 := ⟨α, β, γ, by exact_mod_cast habc⟩
  have hprod'' : ((a : 𝓞 K) - b) * (((a : 𝓞 K) - b * η) * ((a : 𝓞 K) - b * η ^ 2)) =
      11248 * (w : 𝓞 K) ^ 3 := by simpa only [ev_LX] using prod_eq11248 hζ hH
  have cA : IsCoprime G A := cop _ fun z hz hzG hzA => by
    obtain ⟨n1, -, -⟩ := support11248 hζ hz (noBad z hz hzG).1 (noBad z hz hzG).2.1
      (noBad z hz hzG).2.2.1 (noBad z hz hzG).2.2.2 hprod'' hbez
    exact n1 ⟨by rw [← ev_LX]; exact hzG.trans c₀, hzA⟩
  have cY : IsCoprime G Y := cop _ fun z hz hzG hzY => by
    obtain ⟨-, n2, -⟩ := support11248 hζ hz (noBad z hz hzG).1 (noBad z hz hzG).2.1
      (noBad z hz hzG).2.2.1 (noBad z hz hzG).2.2.2 hprod'' hbez
    exact n2 ⟨by rw [← ev_LX]; exact hzG.trans c₀, by rw [← ev_LX]; exact hzY⟩
  have cB : IsCoprime G (2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂ * Q1 ^ n₃ * Q2 ^ n₄ * Q3 ^ n₅ * Q4 ^ n₆) :=
    ((((c2.pow_right.mul_right cl.pow_right).mul_right cq1.pow_right).mul_right
      cq2.pow_right).mul_right cq3.pow_right).mul_right cq4.pow_right
  have cN : IsCoprime G ((11248 : 𝓞 K) ^ 2) := by
    have : (11248 : 𝓞 K) ^ 2 = 2 ^ 8 * 19 ^ 2 * 37 ^ 2 := by norm_num
    rw [this]; exact (c2.pow_right.mul_right c19.pow_right).mul_right c37.pow_right
  have hcube : G * (A * Y * (2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂ * Q1 ^ n₃ * Q2 ^ n₄ * Q3 ^ n₅ *
      Q4 ^ n₆) * (11248 : 𝓞 K) ^ 2) = ((11248 : 𝓞 K) * w) ^ 3 := by
    rw [hXB] at hprod
    linear_combination (11248 : 𝓞 K) ^ 2 * hprod
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow'
    (((cA.mul_right cY).mul_right cB).mul_right cN) hcube
  have hd2 : ¬ (2 : 𝓞 K) ∣ d := fun h2d =>
    i2.not_isUnit (c2.isUnit_of_dvd' (by rw [← hd]; exact (h2d.pow (by norm_num)).mul_right _)
      dvd_rfl)
  exact ⟨n₁, n₂, n₃, n₄, n₅, n₆, u, d, hd2, by rw [hXB, hd]⟩

include hζ in
/-- **The pair form.** `a − ηb = s η^k 2^{n₁} λ^{n₂} π₁₃^{n₃} π̄₁₃^{n₄} π₁₅₁^{n₅} π̄₁₅₁^{n₆} d³`
with `s = ±1` and `d` not divisible by 2, as an identity of pairs. -/
theorem pair_form11248 {a b w : ℤ} (hprim : Primitive a b w)
    (hH : a ^ 3 - b ^ 3 = 11248 * w ^ 3) (hw : w ≠ 0) :
    ∃ (s : ℤ) (k n1 n2 n3 n4 n5 n6 : ℕ) (d : ℤ × ℤ), (s = 1 ∨ s = -1) ∧
      ¬ ((2 : ℤ) ∣ d.1 ∧ (2 : ℤ) ∣ d.2) ∧ LX a b = form6 s k n1 n2 n3 n4 n5 n6 d := by
  obtain ⟨n1, n2, n3, n4, n5, n6, u, dd, hd2, he⟩ := cube_part11248 hζ hprim hH hw
  obtain ⟨s, k, hu⟩ := RectangleQuotientRankFactorization.unit_form hζ u
  have hs : s = 1 ∨ s = -1 := by
    have hunit : IsUnit (ev (η : 𝓞 K) ((s, 0) : ℤ × ℤ)) := by
      have h1 : IsUnit ((s : 𝓞 K) * η ^ k) := by rw [← hu]; exact u.isUnit
      have h2 : ev (η : 𝓞 K) ((s, 0) : ℤ × ℤ) = (s : 𝓞 K) := by simp [ev]
      rw [h2]; exact isUnit_of_mul_isUnit_left h1
    have h1 := RectangleQuotientRankFactorization.znorm_of_isUnit hζ hunit
    simp only [znorm] at h1
    have h2 : (s - 1) * (s + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h | h
    · left; linarith
    · right; linarith
  obtain ⟨dp, hdp⟩ := RectangleQuotientRankFactorization.ev_surj hζ dd
  refine ⟨s, k, n1, n2, n3, n4, n5, n6, dp, hs, ?_,
    RectangleQuotientRankFactorization.ev_inj hζ ?_⟩
  · rintro ⟨⟨e1, he1⟩, ⟨e2, he2⟩⟩
    apply hd2
    refine ⟨ev (η : 𝓞 K) ((e1, e2) : ℤ × ℤ), ?_⟩
    rw [← hdp]
    simp only [ev, he1, he2]
    push_cast
    ring
  · rw [ev_form6 (RectangleQuotientRankFactorization.eta_rel hζ), he, hu, hdp]
    ring

end Eisenstein

end OMA.SemiMagicCubes.ExclusiveDiagonal1406Dual

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Dual.ev_form6
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Dual.znorm_form6
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Dual.prod_eq11248
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Dual.nineteen_eq
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Dual.p37_eq
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Dual.support11248
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Dual.cube_part11248
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Dual.pair_form11248
