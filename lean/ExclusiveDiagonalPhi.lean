import ExclusiveDiagonalKummer
import RectangleQuotientRankFactorization

/-! # The φ-side of the 3-isogeny descent on `E : y² = x³ + 784`

`ExclusiveDiagonalKummer` gives the exact image of the Kummer map `P ↦ [y − 28]`. Its kernel
`ker κ` is the image of `φ̂ : H → E`, where `H : t³ − v³ = 56w³` is the curve `E/⟨T⟩` and
`φ̂(t : v : w) = (tv/w², (t³ + v³)/(2w³))`. This file proves, with no hypothesis:

* `lift_H`: every rational point with `κ(P) = 0` is `φ̂` of a primitive integer point of `H`
  with `w ≠ 0`. The cube root `U` of `y − 28` and `V = x/U` satisfy `V³ − U³ = 56`.
* `cube_part56`: for every primitive point of `H` with `w ≠ 0`, the descent element
  `X = t − ηv ∈ ℤ[η]` is `2^{n₁} λ^{n₂} π₁^{n₃} π₂^{n₄} · d³ · u`, with `u` a unit,
  `λ = η − 1`, `π₁ = 1 − 2η` and `π₂ = 3 + 2η`, `π₁π₂ = 7` (`seven_eq`). The proof is unique
  factorization in `ℤ[η]` (class number one) with the product `(t − v) X X̄ = 56w³`.
  Away from `2, 3, 7`, no prime divides two of the factors (`support56`).
* `phi_class`: both together, for every rational point with `κ(P) = 0`.

It reuses the Eisenstein toolkit of `RectangleQuotientRankFactorization`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalPhi

open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalTorsion ExclusiveDiagonalKummer
  RectangleQuotientRankDual NumberField

/-! ## From `ker κ` to the cover `H` -/

/-- Two rationals over a common denominator, with a primitive integer triple. -/
lemma exists_primitive' (a b : ℚ) :
    ∃ t v w : ℤ, Primitive t v w ∧ 0 < w ∧ a = t / w ∧ b = v / w := by
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = a.num * b.den := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℤ, V = b.num * a.den := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W : ℤ, W = a.den * b.den := ⟨_, rfl⟩
  have hW : 0 < W := by rw [hWd]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Int.gcd ((Int.gcd T V : ℕ) : ℤ) W := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact Int.gcd_pos_of_ne_zero_right _ hW.ne'
  have dT : (g : ℤ) ∣ T := by
    rw [hg]; exact (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
  have dV : (g : ℤ) ∣ V := by
    rw [hg]; exact (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)
  have dW : (g : ℤ) ∣ W := by rw [hg]; exact Int.gcd_dvd_right _ _
  obtain ⟨t, ht⟩ := dT
  obtain ⟨v, hv⟩ := dV
  obtain ⟨w, hw⟩ := dW
  have hg0' : (0 : ℤ) < g := by exact_mod_cast hg0
  have hw0 : 0 < w := by
    rcases lt_trichotomy w 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hw; omega
    · exact h
  refine ⟨t, v, w, fun q hq ⟨h1, h2, h3⟩ => ?_, hw0, ?_, ?_⟩
  · have e1 : ((q : ℤ) * g) ∣ T := by rw [ht, mul_comm (g : ℤ)]; exact mul_dvd_mul_right h1 _
    have e2 : ((q : ℤ) * g) ∣ V := by rw [hv, mul_comm (g : ℤ)]; exact mul_dvd_mul_right h2 _
    have e3 : ((q : ℤ) * g) ∣ W := by rw [hw, mul_comm (g : ℤ)]; exact mul_dvd_mul_right h3 _
    have e12 : q * g ∣ Int.gcd T V := Int.dvd_gcd (by exact_mod_cast e1) (by exact_mod_cast e2)
    have e4 : q * g ∣ Int.gcd ((Int.gcd T V : ℕ) : ℤ) W :=
      Int.dvd_gcd (by exact_mod_cast e12) (by exact_mod_cast e3)
    rw [← hg] at e4
    have := Nat.le_of_dvd hg0 e4
    have := hq.two_le
    nlinarith
  · have ha : a = (T : ℚ) / W := by
      rw [hT, hWd]; push_cast
      rw [mul_div_mul_right _ _ (by positivity : (b.den : ℚ) ≠ 0), Rat.num_div_den]
    rw [ha, ht, hw]; push_cast
    rw [mul_div_mul_left _ _ (by exact_mod_cast hg0.ne' : (g : ℚ) ≠ 0)]
  · have hb : b = (V : ℚ) / W := by
      rw [hV, hWd]; push_cast
      rw [mul_comm (a.den : ℚ) (b.den : ℚ), mul_div_mul_right _ _ (by positivity : (a.den : ℚ) ≠ 0),
        Rat.num_div_den]
    rw [hb, hv, hw]; push_cast
    rw [mul_div_mul_left _ _ (by exact_mod_cast hg0.ne' : (g : ℚ) ≠ 0)]

/-- **Lift to the cover.** A rational point with trivial Kummer class is
`φ̂(t : v : w) = (tv/w², (t³ + v³)/(2w³))` for a primitive integer point of
`H : t³ − v³ = 56w³` with `w ≠ 0`. -/
theorem lift_H {x y : ℚ} (h : E.Nonsingular x y) (hk : kappa (.some x y h) = 0) :
    ∃ t v w : ℤ, Primitive t v w ∧ w ≠ 0 ∧ t ^ 3 - v ^ 3 = 56 * w ^ 3 ∧
      x = (t * v : ℚ) / w ^ 2 ∧ y = ((t : ℚ) ^ 3 + v ^ 3) / (2 * w ^ 3) := by
  have hy : y ≠ 28 := by
    rintro rfl
    rw [kappa_apply, kap_some] at hk
    unfold kapY at hk
    rw [if_pos rfl] at hk
    exact absurd hk (by decide)
  obtain ⟨U, hU⟩ := kummer_exact h hy
  rw [hk, ZMod.val_zero, pow_zero, one_mul] at hU
  have hU0 : U ≠ 0 := by
    rintro rfl
    exact hy (by linear_combination hU)
  have e := eqn h
  have hV3 : (x / U) ^ 3 = y + 28 := by
    rw [div_pow]
    field_simp
    linear_combination -e + (y + 28) * hU
  obtain ⟨t, v, w, hp, hw, ht, hv⟩ := exists_primitive' (x / U) U
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have hH : (t : ℚ) ^ 3 - v ^ 3 = 56 * w ^ 3 := by
    have : (x / U) ^ 3 - U ^ 3 = 56 := by linear_combination hV3 + hU
    rw [ht, hv, div_pow, div_pow] at this
    field_simp at this
    linear_combination this
  refine ⟨t, v, w, hp, hw.ne', by exact_mod_cast hH, ?_, ?_⟩
  · have hx : x = (x / U) * U := by field_simp
    rw [hx, ht, hv]
    field_simp
  · have hy' : y = ((x / U) ^ 3 + U ^ 3) / 2 := by linear_combination -hV3 / 2 + hU / 2
    rw [hy', ht, hv, div_pow, div_pow]
    field_simp

/-! ## Unique factorization in `ℤ[η]` -/

section Eisenstein

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

/-- The descent element `X = t − ηv` as a pair. -/
def LX (t v : ℤ) : ℤ × ℤ := (t, -v)

/-- `π₁ = 1 − 2η` and `π₂ = 3 + 2η`, the two primes above 7. -/
def pi1 : ℤ × ℤ := (1, -2)
def pi2 : ℤ × ℤ := (3, 2)

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma ev_LX (t v : ℤ) {z : 𝓞 K} : ev z (LX t v) = (t : 𝓞 K) - v * z := by
  simp only [ev, LX]; push_cast; ring

omit [IsCyclotomicExtension {3} ℚ K] in
lemma prod_eq56 {t v w : ℤ} (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) :
    ((t : 𝓞 K) - v) * (ev (η : 𝓞 K) (LX t v) * ev ((η : 𝓞 K) ^ 2) (LX t v)) =
      56 * (w : 𝓞 K) ^ 3 := by
  rw [ev_norm (RectangleQuotientRankFactorization.eta_rel hζ)]
  have h : (t - v) * znorm (LX t v) = 56 * w ^ 3 := by
    simp only [znorm, LX]; linear_combination hH
  exact_mod_cast h

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma seven_eq : (7 : 𝓞 K) = ev (η : 𝓞 K) pi1 * ev (η : 𝓞 K) pi2 := by
  simp only [ev, pi1, pi2]; push_cast
  linear_combination (4 : 𝓞 K) * RectangleQuotientRankFactorization.eta_rel hζ

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- `3 = (1 − η)(1 − η²)`. -/
lemma three_eq : (3 : 𝓞 K) = (1 - (η : 𝓞 K)) * (1 - (η : 𝓞 K) ^ 2) := by
  linear_combination RectangleQuotientRankFactorization.eta_rel hζ -
    RectangleQuotientRankFactorization.eta_cube hζ

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- No prime `z ∤ 42` divides two of `A = T − V`, `X = T − Vη`, `X̄ = T − Vη²`. -/
lemma support56 {T V W z : 𝓞 K} (hz : Prime z) (h2 : ¬ z ∣ 2) (h3 : ¬ z ∣ 3) (h7 : ¬ z ∣ 7)
    (hprod : (T - V) * ((T - V * η) * (T - V * η ^ 2)) = 56 * W ^ 3)
    (hbez : ∃ a b c : 𝓞 K, a * T + b * V + c * W = 1) :
    ¬ (z ∣ T - V * η ∧ z ∣ T - V) ∧ ¬ (z ∣ T - V * η ∧ z ∣ T - V * η ^ 2) ∧
    ¬ (z ∣ T - V ∧ z ∣ T - V * η ^ 2) := by
  obtain ⟨a, b, c, hbez⟩ := hbez
  have h3' := three_eq hζ
  have hκ : ¬ z ∣ 56 := fun h => by
    rw [show (56 : 𝓞 K) = 2 ^ 3 * 7 by norm_num] at h
    rcases hz.dvd_or_dvd h with h | h
    · exact h2 (hz.dvd_of_dvd_pow h)
    · exact h7 h
  have hW : ∀ y, z ∣ y → y ∣ 56 * W ^ 3 → z ∣ W := fun y hy hyk =>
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
        -- `(η − η²)² = −3`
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

/-- **The cube part of `X = t − ηv`.** For a primitive point of `H` with `w ≠ 0`,
`X = 2^{n₁} λ^{n₂} π₁^{n₃} π₂^{n₄} d³ u` with `u` a unit. -/
theorem cube_part56 {t v w : ℤ} (hprim : Primitive t v w) (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3)
    (hw : w ≠ 0) :
    ∃ (n₁ n₂ n₃ n₄ : ℕ) (u : (𝓞 K)ˣ) (d : 𝓞 K),
      ev (η : 𝓞 K) (LX t v) = 2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂ * ev (η : 𝓞 K) pi1 ^ n₃ *
        ev (η : 𝓞 K) pi2 ^ n₄ * (d ^ 3 * u) := by
  have hprod := prod_eq56 hζ hH
  have hprod' := hprod
  simp only [ev_LX] at hprod'
  set X := ev (η : 𝓞 K) (LX t v) with hXdef
  set Y := ev ((η : 𝓞 K) ^ 2) (LX t v) with hYdef
  set A : 𝓞 K := (t : 𝓞 K) - v with hAdef
  set P1 := ev (η : 𝓞 K) pi1
  set P2 := ev (η : 𝓞 K) pi2
  have hW0 : (w : 𝓞 K) ≠ 0 := by exact_mod_cast hw
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hprod
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hW0) hprod.symm
  have i2 : Irreducible (2 : 𝓞 K) := by
    simpa using RectangleQuotientRankFactorization.irreducible_inert hζ Nat.prime_two (by norm_num)
  have il := RectangleQuotientRankFactorization.lam_irreducible hζ
  have ip1 : Irreducible P1 :=
    RectangleQuotientRankFactorization.irreducible_of_znorm hζ (by norm_num [znorm, pi1])
  have ip2 : Irreducible P2 :=
    RectangleQuotientRankFactorization.irreducible_of_znorm hζ (by norm_num [znorm, pi2])
  obtain ⟨n₁, G₁, h₁, e₁⟩ := WfDvdMonoid.max_power_factor' hX0 i2.not_isUnit
  have g₁ : G₁ ≠ 0 := by rintro rfl; exact hX0 (by rw [e₁, mul_zero])
  obtain ⟨n₂, G₂, h₂, e₂⟩ := WfDvdMonoid.max_power_factor' g₁ il.not_isUnit
  have g₂ : G₂ ≠ 0 := by rintro rfl; exact g₁ (by rw [e₂, mul_zero])
  obtain ⟨n₃, G₃, h₃, e₃⟩ := WfDvdMonoid.max_power_factor' g₂ ip1.not_isUnit
  have g₃ : G₃ ≠ 0 := by rintro rfl; exact g₂ (by rw [e₃, mul_zero])
  obtain ⟨n₄, G, h₄, e₄⟩ := WfDvdMonoid.max_power_factor' g₃ ip2.not_isUnit
  have hG : G ≠ 0 := by rintro rfl; exact g₃ (by rw [e₄, mul_zero])
  have c₃ : G ∣ G₃ := Dvd.intro_left _ e₄.symm
  have c₂ : G ∣ G₂ := c₃.trans (Dvd.intro_left _ e₃.symm)
  have c₁ : G ∣ G₁ := c₂.trans (Dvd.intro_left _ e₂.symm)
  have c₀ : G ∣ X := c₁.trans (Dvd.intro_left _ e₁.symm)
  have hXB : X = (2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂ * P1 ^ n₃ * P2 ^ n₄) * G := by
    rw [e₁, e₂, e₃, e₄]; ring
  have h3l : (3 : 𝓞 K) = -((η : 𝓞 K) ^ 2) * ((η : 𝓞 K) - 1) ^ 2 := by
    linear_combination ((η : 𝓞 K) - 2) * RectangleQuotientRankFactorization.eta_cube hζ +
      RectangleQuotientRankFactorization.eta_rel hζ
  have noBad : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ 2 ∧ ¬ z ∣ 3 ∧ ¬ z ∣ 7 := by
    intro z hz hzG
    refine ⟨fun h => h₁ ?_, fun h => h₂ ?_, fun h => ?_⟩
    · exact (hz.irreducible.associated_of_dvd i2 h).symm.dvd.trans (hzG.trans c₁)
    · rw [h3l] at h
      rcases hz.dvd_or_dvd h with h | h
      · exact absurd (isUnit_of_dvd_unit h (IsUnit.neg (IsUnit.pow 2
          (IsUnit.of_mul_eq_one ((η : 𝓞 K) ^ 2) (by
            linear_combination RectangleQuotientRankFactorization.eta_cube hζ))))) hz.not_isUnit
      · exact (hz.irreducible.associated_of_dvd il (hz.dvd_of_dvd_pow h)).symm.dvd.trans
          (hzG.trans c₂)
    · rw [seven_eq hζ] at h
      rcases hz.dvd_or_dvd h with h | h
      · exact h₃ ((hz.irreducible.associated_of_dvd ip1 h).symm.dvd.trans (hzG.trans c₃))
      · exact h₄ ((hz.irreducible.associated_of_dvd ip2 h).symm.dvd.trans hzG)
  have cop : ∀ y : 𝓞 K, (∀ z : 𝓞 K, Prime z → z ∣ G → z ∣ y → False) → IsCoprime G y :=
    fun y hy => isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzy => hy z hz hzG hzy
  have c2 : IsCoprime G 2 := cop _ fun z hz hzG h => (noBad z hz hzG).1 h
  have c7 : IsCoprime G 7 := cop _ fun z hz hzG h => (noBad z hz hzG).2.2 h
  have cl : IsCoprime G ((η : 𝓞 K) - 1) := cop _ fun z hz hzG hzl =>
    (noBad z hz hzG).2.1 (hzl.trans ⟨-((η : 𝓞 K) ^ 2) * ((η : 𝓞 K) - 1), by rw [h3l]; ring⟩)
  have cp1 : IsCoprime G P1 := cop _ fun z hz hzG h =>
    (noBad z hz hzG).2.2 (h.trans ⟨P2, seven_eq hζ⟩)
  have cp2 : IsCoprime G P2 := cop _ fun z hz hzG h =>
    (noBad z hz hzG).2.2 (h.trans ⟨P1, by rw [seven_eq hζ]; ring⟩)
  obtain ⟨a, b, c, habc⟩ := RectangleQuotientRankFactorization.primitive_bezout hprim
  have hbez : ∃ a b c : 𝓞 K, a * t + b * v + c * w = 1 := ⟨a, b, c, by exact_mod_cast habc⟩
  have hprod'' : ((t : 𝓞 K) - v) * (((t : 𝓞 K) - v * η) * ((t : 𝓞 K) - v * η ^ 2)) =
      56 * (w : 𝓞 K) ^ 3 := by linear_combination hprod'
  have cA : IsCoprime G A := cop _ fun z hz hzG hzA => by
    obtain ⟨n1, -, -⟩ := support56 hζ hz (noBad z hz hzG).1 (noBad z hz hzG).2.1
      (noBad z hz hzG).2.2 hprod'' hbez
    exact n1 ⟨by rw [← ev_LX]; exact hzG.trans c₀, hzA⟩
  have cY : IsCoprime G Y := cop _ fun z hz hzG hzY => by
    obtain ⟨-, n2, -⟩ := support56 hζ hz (noBad z hz hzG).1 (noBad z hz hzG).2.1
      (noBad z hz hzG).2.2 hprod'' hbez
    exact n2 ⟨by rw [← ev_LX]; exact hzG.trans c₀, by rw [← ev_LX]; exact hzY⟩
  have cB : IsCoprime G (2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂ * P1 ^ n₃ * P2 ^ n₄) :=
    ((c2.pow_right.mul_right cl.pow_right).mul_right cp1.pow_right).mul_right cp2.pow_right
  have c56 : IsCoprime G ((56 : 𝓞 K) ^ 2) := by
    have : (56 : 𝓞 K) ^ 2 = 2 ^ 6 * 7 ^ 2 := by norm_num
    rw [this]; exact c2.pow_right.mul_right c7.pow_right
  have hcube : G * (A * Y * (2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂ * P1 ^ n₃ * P2 ^ n₄) *
      (56 : 𝓞 K) ^ 2) = ((56 : 𝓞 K) * w) ^ 3 := by
    rw [hXB] at hprod
    linear_combination (56 : 𝓞 K) ^ 2 * hprod
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow'
    (((cA.mul_right cY).mul_right cB).mul_right c56) hcube
  exact ⟨n₁, n₂, n₃, n₄, u, d, by rw [hXB, hd]⟩

end Eisenstein

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **The φ-class of a point of `ker κ`.** Every rational point of `E` with `κ(P) = 0` is
`φ̂(t : v : w)` for a primitive point of `t³ − v³ = 56w³` with `w ≠ 0`, and in
`ℤ[η] = 𝓞(ℚ(ζ₃))` the descent element is `t − ηv = 2^{n₁} λ^{n₂} π₁^{n₃} π₂^{n₄} d³ u`. -/
theorem phi_class {x y : ℚ} (h : E.Nonsingular x y) (hk : kappa (.some x y h) = 0) :
    ∃ t v w : ℤ, Primitive t v w ∧ w ≠ 0 ∧ t ^ 3 - v ^ 3 = 56 * w ^ 3 ∧
      x = (t * v : ℚ) / w ^ 2 ∧ y = ((t : ℚ) ^ 3 + v ^ 3) / (2 * w ^ 3) ∧
      ∃ (n₁ n₂ n₃ n₄ : ℕ) (u : (𝓞 (CyclotomicField 3 ℚ))ˣ) (d : 𝓞 (CyclotomicField 3 ℚ)),
        let η := (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger
        (t : 𝓞 (CyclotomicField 3 ℚ)) - v * η = 2 ^ n₁ * (η - 1) ^ n₂ * ev η pi1 ^ n₃ *
          ev η pi2 ^ n₄ * (d ^ 3 * u) := by
  obtain ⟨t, v, w, hp, hw, hH, hx, hy⟩ := lift_H h hk
  refine ⟨t, v, w, hp, hw, hH, hx, hy, ?_⟩
  obtain ⟨n₁, n₂, n₃, n₄, u, d, he⟩ :=
    cube_part56 (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hp hH hw
  refine ⟨n₁, n₂, n₃, n₄, u, d, ?_⟩
  intro η
  rw [← he, ev_LX]

end OMA.SemiMagicCubes.ExclusiveDiagonalPhi

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalPhi.lift_H
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalPhi.cube_part56
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalPhi.phi_class
