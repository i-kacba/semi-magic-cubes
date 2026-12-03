import RectangleQuotientRankDual
import RectangleQuotientRank

/-!
# Division by `φ` for the 64477/67 descent

`RectangleQuotientRank` proves the φ̂-side (`E → H`), and `RectangleQuotientRankDual` with
`RectangleQuotientRankFactorization` proves the φ-side class statement `DualDescent`. This file
turns a factorization `L₁ = s (√−3)^j γ³` into a point of `E`.

* `D1_eq`: the integer point `(F, G, M) = ((−1)^j s N(γ) γ', w)`, `γ' = (√−3)^j γ`, of the cubic
  model `D₁ : (c₁ − 2c₀)(F,G) − 402 N(F,G) M − κ M³ = 0` of `E`. It satisfies
  `D₁(F,G,M) = H(t,v,w)` exactly.
* `E_point`: `X = −2cM/ℓ₂`, `Y = −3cF/ℓ₂`, `ℓ₂ = F − 2G + 134M`, is a rational point of
  `E : Y² = X³ + (201X + c)²`. This is division by `φ`.
* `exists_primitive`: primitive representatives of nonzero triples.

`RectangleQuotientRankTermination` closes the descent with the 3-adic measure `v₃(w)`.
-/

namespace OMA.SemiMagicCubes.RectangleQuotientRankDescent

open RectangleQuotientRankDual RectangleQuotientRank

/-- The cubic model `D₁` of `E`, homogeneous in `(F, G, M)`. -/
def D1 (F G M : ℤ) : ℤ :=
  (3 * F ^ 2 * G - 3 * F * G ^ 2 - 2 * (F ^ 3 + G ^ 3 - 3 * F * G ^ 2)) -
    402 * (F ^ 2 - F * G + G ^ 2) * M - 2228301565440 * M ^ 3

/-- The `D₁`-point attached to a factorization `L₁ = s (√−3)^j γ³`. -/
def dualF (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2) : ℤ :=
  (-1) ^ (j : ℕ) * s * znorm γ * (zmul (sqrt3pow j) γ).1

def dualG (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2) : ℤ :=
  (-1) ^ (j : ℕ) * s * znorm γ * (zmul (sqrt3pow j) γ).2

/-- `D₁(F, G, w) = H(t, v, w)` for the point attached to `L₁ = s (√−3)^j γ³`. -/
theorem D1_eq {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hdec : L1 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) :
    D1 (dualF s γ j) (dualG s γ j) w =
      t ^ 3 - v ^ 3 - 402 * t * v * w - 2228303971544 * w ^ 3 := by
  have h1 : v - 134 * w = s * (zmul (sqrt3pow j) (zcube γ)).1 := congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (sqrt3pow j) (zcube γ)).2 := congrArg Prod.snd hdec
  have hv : v = s * (zmul (sqrt3pow j) (zcube γ)).1 + 134 * w := by linarith
  have ht : t = s * (zmul (sqrt3pow j) (zcube γ)).2 - s * (zmul (sqrt3pow j) (zcube γ)).1 -
      134 * w := by linarith
  subst hv ht
  obtain ⟨f, g⟩ := γ
  rcases j with ⟨_ | _ | j, hj⟩
  · simp only [D1, dualF, dualG, zmul, zcube, sqrt3pow, znorm]; push_cast; ring
  · simp only [D1, dualF, dualG, zmul, zcube, sqrt3pow, znorm]; push_cast; ring
  · omega

/-- `ℓ₂ = F − 2G + 134M` at the attached `D₁`-point. -/
def ell (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2) (w : ℤ) : ℤ := dualF s γ j - 2 * dualG s γ j + 134 * w

/-- The abscissa `X = −2cw/ℓ₂` of the image point on `E`. -/
def EX (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2) (w : ℤ) : ℚ :=
  -2 * 1114151985772 * (w : ℚ) / (ell s γ j w : ℚ)

/-- The ordinate `Y = −3cF/ℓ₂` of the image point on `E`. -/
def EY (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2) (w : ℤ) : ℚ :=
  -3 * 1114151985772 * (dualF s γ j : ℚ) / (ell s γ j w : ℚ)

/-- Division by `φ`: a factorization `L₁ = s (√−3)^j γ³` of a point of `H` gives the rational
point `(EX, EY)` of `E : Y² = X³ + (201X + c)²`. -/
theorem E_point {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ)))
    (hℓ : ell s γ j w ≠ 0) :
    EY s γ j w ^ 2 = EX s γ j w ^ 3 + (201 * EX s γ j w + 1114151985772) ^ 2 := by
  have hD : D1 (dualF s γ j) (dualG s γ j) w = 0 := by rw [D1_eq hdec]; linarith
  have hℓq : (ell s γ j w : ℚ) ≠ 0 := by exact_mod_cast hℓ
  have hX : (ell s γ j w : ℚ) * EX s γ j w = -2 * 1114151985772 * w := by
    unfold EX; field_simp
  have hY : (ell s γ j w : ℚ) * EY s γ j w = -3 * 1114151985772 * dualF s γ j := by
    unfold EY; field_simp
  have hDq : (D1 (dualF s γ j) (dualG s γ j) w : ℚ) = 0 := by exact_mod_cast hD
  simp only [D1] at hDq
  push_cast at hDq
  have hell : (ell s γ j w : ℚ) = dualF s γ j - 2 * dualG s γ j + 134 * w := by
    unfold ell; push_cast; ring
  have h1 : (ell s γ j w : ℚ) ^ 3 *
      (EY s γ j w ^ 2 - EX s γ j w ^ 3 - (201 * EX s γ j w + 1114151985772) ^ 2) = 0 := by
    have e : (ell s γ j w : ℚ) ^ 3 *
        (EY s γ j w ^ 2 - EX s γ j w ^ 3 - (201 * EX s γ j w + 1114151985772) ^ 2) =
        (ell s γ j w : ℚ) * ((ell s γ j w : ℚ) * EY s γ j w) ^ 2 -
          ((ell s γ j w : ℚ) * EX s γ j w) ^ 3 -
          (ell s γ j w : ℚ) * (201 * ((ell s γ j w : ℚ) * EX s γ j w) +
            1114151985772 * (ell s γ j w : ℚ)) ^ 2 := by ring
    rw [e, hX, hY, hell]
    linear_combination (-4 * (1114151985772 : ℚ) ^ 2) * hDq
  have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hℓq)
  linear_combination h2

/-- Primitive representatives of nonzero triples. -/
lemma exists_primitive (t v w : ℤ) (hw : w ≠ 0) :
    ∃ g t₀ v₀ w₀ : ℤ, 0 < g ∧ t = g * t₀ ∧ v = g * v₀ ∧ w = g * w₀ ∧ Primitive t₀ v₀ w₀ := by
  set g : ℤ := ((Int.gcd ((Int.gcd t v : ℕ) : ℤ) w : ℕ) : ℤ) with hgdef
  have hg0 : 0 < g := by
    rw [hgdef]; exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hw
  have hgt : g ∣ t := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left t v)
  have hgv : g ∣ v := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right t v)
  have hgw : g ∣ w := Int.gcd_dvd_right _ _
  obtain ⟨t₀, ht⟩ := hgt
  obtain ⟨v₀, hv⟩ := hgv
  obtain ⟨w₀, hw'⟩ := hgw
  refine ⟨g, t₀, v₀, w₀, hg0, ht, hv, hw', ?_⟩
  intro q hq ⟨hqt, hqv, hqw⟩
  have h1 : g * q ∣ t := by rw [ht]; exact mul_dvd_mul_left g hqt
  have h2 : g * q ∣ v := by rw [hv]; exact mul_dvd_mul_left g hqv
  have h3 : g * q ∣ w := by rw [hw']; exact mul_dvd_mul_left g hqw
  have hqg : g * q ∣ g := Int.dvd_coe_gcd (Int.dvd_coe_gcd h1 h2) h3
  have hq1 : (q : ℤ) ∣ 1 := by
    obtain ⟨c, hc⟩ := hqg
    exact ⟨c, by
      have : g * 1 = g * ((q : ℤ) * c) := by linear_combination hc
      exact mul_left_cancel₀ hg0.ne' this⟩
  have := Int.eq_one_of_dvd_one (by positivity) hq1
  exact hq.ne_one (by exact_mod_cast this)

end OMA.SemiMagicCubes.RectangleQuotientRankDescent

#print axioms OMA.SemiMagicCubes.RectangleQuotientRankDescent.D1_eq
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankDescent.E_point
