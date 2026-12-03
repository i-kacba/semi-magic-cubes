import ExclusiveDiagonal1406Curve
import ExclusiveDiagonal3926Descent

/-! # The rational Kummer map of the 3-descent on `y² = x³ + 16·1406²`

For the class `(37,1,38)` the curve is `E₆ : y² = x³ + c²` with `c = 4k = 5624`, `k = 1406`
(`ExclusiveDiagonal1406Curve`), and `T = (0, c)`. With `(y − c)(y + c) = x³` and
`(y + c) − (y − c) = 2c = 11248 = 2⁴·19·37`, for a prime `p` the value `kap p P` is the exponent
of `p` in the class of `y − c` modulo cubes. At `T` it is the class of `1/(2c)`.

This is `ExclusiveDiagonal3926Descent` with `(13, 151)` replaced by `(19, 37)`. The generic
`rat_cube`, `val3`, `v_self` and `v_prime_other` are reused from there. It proves, with no
hypothesis:

* `kap_add`: `kap p` is additive for every prime `p` (`kappa p : E₆(ℚ) →+ ℤ/3`), via
  `cube_id` and `line_kap`.
* `kap_eq_zero`: `kap p = 0` for every prime `p ∉ {2, 19, 37}`.
* `kummer_exact`: `y − c = 2^{κ₂} 19^{κ₁₉} 37^{κ₃₇} U³` for every affine point with `y ≠ c`.
* `kap_T`, `kap_P1`: the classes `(2,2,2)` and `(0,0,1)` of `T` and `P₁ = (−148, 5328)`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent

open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonal1406Curve
open ExclusiveDiagonal3926Descent (rat_cube val3 v_self v_prime_other)

instance fact19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance fact37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩

/-! ## Valuations of `2c = 11248 = 2⁴·19·37` -/

lemma pv2 : padicValNat 2 11248 = 4 := by
  rw [show (11248 : ℕ) = 2 ^ 4 * 703 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma pv19 : padicValNat 19 11248 = 1 := by
  rw [show (11248 : ℕ) = 19 * 592 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma pv37 : padicValNat 37 11248 = 1 := by
  rw [show (11248 : ℕ) = 37 * 304 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma v2c_2 : padicValRat 2 11248 = 4 := by
  have h := padicValRat.of_nat (p := 2) (n := 11248)
  rw [pv2] at h; exact_mod_cast h

lemma v2c_19 : padicValRat 19 11248 = 1 := by
  have h := padicValRat.of_nat (p := 19) (n := 11248)
  rw [pv19] at h; exact_mod_cast h

lemma v2c_37 : padicValRat 37 11248 = 1 := by
  have h := padicValRat.of_nat (p := 37) (n := 11248)
  rw [pv37] at h; exact_mod_cast h

/-- A prime dividing `11248` is `2`, `19` or `37`. -/
lemma prime_dvd_2c {p : ℕ} (hp : p.Prime) (hd : p ∣ 11248) : p = 2 ∨ p = 19 ∨ p = 37 := by
  rw [show (11248 : ℕ) = 2 ^ 4 * 19 * 37 by norm_num] at hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1))

lemma v2c_other {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (h19 : p ≠ 19) (h37 : p ≠ 37) :
    padicValRat p 11248 = 0 := by
  have h := padicValRat.of_nat (p := p) (n := 11248)
  rw [padicValNat.eq_zero_of_not_dvd (fun hd => by
    rcases prime_dvd_2c hp.out hd with e | e | e
    · exact h2 e
    · exact h19 e
    · exact h37 e)] at h
  exact_mod_cast h

/-! ## Valuations of `y − c` -/

/-- **Valuations of `y − c`.** If `3 ∣ v_p(2c)`, then `3 ∣ v_p(y − c)`. -/
theorem delta_val {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 31629376) (hx : x ≠ 0) {p : ℕ}
    [Fact p.Prime] (hv : (3 : ℤ) ∣ padicValRat p 11248) :
    (3 : ℤ) ∣ padicValRat p (y - 5624) := by
  have hAB : (y - 5624) * (y + 5624) = x ^ 3 := by linear_combination heq
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hA : y - 5624 ≠ 0 := fun h => hx3 (by rw [← hAB, h, zero_mul])
  have hB : y + 5624 ≠ 0 := fun h => hx3 (by rw [← hAB, h, mul_zero])
  have hBA : (y + 5624) + -(y - 5624) = 11248 := by ring
  have hBA0 : (y + 5624) + -(y - 5624) ≠ 0 := by rw [hBA]; norm_num
  have e1 : padicValRat p (y - 5624) + padicValRat p (y + 5624) = 3 * padicValRat p x := by
    rw [← padicValRat.mul hA hB, hAB, padicValRat.pow]; push_cast; ring
  have e3 : padicValRat p (y - 5624) ≠ padicValRat p (y + 5624) →
      padicValRat p 11248 = min (padicValRat p (y + 5624)) (padicValRat p (y - 5624)) :=
    fun hne => by
      rw [← hBA, padicValRat.add_eq_min hBA0 hB (neg_ne_zero.mpr hA)
        (by rw [padicValRat.neg]; exact hne.symm), padicValRat.neg]
  have m1 := min_le_left (padicValRat p (y + 5624)) (padicValRat p (y - 5624))
  have m2 := min_le_right (padicValRat p (y + 5624)) (padicValRat p (y - 5624))
  have m3 := min_choice (padicValRat p (y + 5624)) (padicValRat p (y - 5624))
  generalize min (padicValRat p (y + 5624)) (padicValRat p (y - 5624)) = m at e3 m1 m2 m3
  omega

/-! ## The Kummer map at a prime `p` -/

/-- The exponent of `p` in the class of `y − c` modulo cubes; at `T6` (`y = c`), the class of
`1/(y + c) = 1/11248`. -/
def kapY (p : ℕ) (y : ℚ) : ZMod 3 :=
  if y = 5624 then -((padicValRat p 11248 : ℤ) : ZMod 3)
  else ((padicValRat p (y - 5624) : ℤ) : ZMod 3)

/-- The Kummer map at `p`. -/
def kap (p : ℕ) : E6.Point → ZMod 3
  | .zero => 0
  | .some _ y _ => kapY p y

@[simp] lemma kap_zero (p : ℕ) : kap p 0 = 0 := rfl
@[simp] lemma kap_some (p : ℕ) {x y : ℚ} (h : E6.Nonsingular x y) : kap p (.some x y h) = kapY p y :=
  rfl

section Prime

variable (p : ℕ) [Fact p.Prime]

/-- Away from `−T6`, the class is also minus the exponent of `p` in `y + c`. -/
lemma kapY_alt {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 31629376) (hne : y ≠ -5624) :
    kapY p y = -((padicValRat p (y + 5624) : ℤ) : ZMod 3) := by
  unfold kapY
  split_ifs with hc
  · subst hc
    rw [show (5624 : ℚ) + 5624 = 11248 by norm_num]
  · have hx : x ≠ 0 := by
      rintro rfl
      have h0 : (y - 5624) * (y + 5624) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp h0 with h | h
      · exact hc (by linarith)
      · exact hne (by linarith)
    have hA : y - 5624 ≠ 0 := sub_ne_zero.mpr hc
    have hB : y + 5624 ≠ 0 := fun h => hne (by linarith)
    have e1 : padicValRat p (y - 5624) + padicValRat p (y + 5624) = 3 * padicValRat p x := by
      rw [← padicValRat.mul hA hB,
        show (y - 5624) * (y + 5624) = x ^ 3 by linear_combination heq, padicValRat.pow]
      push_cast; ring
    have e2 := congrArg (fun z : ℤ => (z : ZMod 3)) e1
    push_cast at e2
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul] at e2
    linear_combination e2

lemma kapY_neg {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 31629376) : kapY p (-y) = -kapY p y := by
  by_cases h1 : y = 5624
  · subst h1
    unfold kapY
    rw [if_neg (by norm_num), if_pos rfl, show (-5624 : ℚ) - 5624 = -11248 by norm_num,
      padicValRat.neg, neg_neg]
  by_cases h2 : y = -5624
  · subst h2
    unfold kapY
    rw [if_pos (by norm_num), if_neg (by norm_num), show (-5624 : ℚ) - 5624 = -11248 by norm_num,
      padicValRat.neg]
  rw [kapY_alt p heq h2]
  unfold kapY
  rw [if_neg (fun h => h2 (by linarith)), show -y - 5624 = -(y + 5624) by ring,
    padicValRat.neg, neg_neg]

/-- **The cube identity.** For the line `y = l (X − x₁) + y₁` through two points of `E`, with
third abscissa `x₃ = l² − x₁ − x₂`, the product of `y − c` over the three points is a cube. -/
theorem cube_id {x1 y1 x2 l c : ℚ} (hc : c ^ 2 = 31629376)
    (hA : 2 * l * (y1 - l * x1) + (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2)) = 0)
    (hB : (y1 - l * x1) ^ 2 - 31629376 - x1 * x2 * (l ^ 2 - x1 - x2) = 0) :
    (y1 - c) * (l * (x2 - x1) + y1 - c) * (l * ((l ^ 2 - x1 - x2) - x1) + y1 - c) =
      (y1 - l * x1 - c) ^ 3 := by
  linear_combination (-l ^ 3) * hB - l ^ 2 * (c - (y1 - l * x1)) * hA + l ^ 3 * hc

/-- **Three collinear points have total class `0`.** -/
theorem line_kap {x1 y1 x2 y2 l : ℚ} (h1 : y1 ^ 2 = x1 ^ 3 + 31629376)
    (h2 : y2 ^ 2 = x2 ^ 3 + 31629376) (hl : y2 = l * (x2 - x1) + y1)
    (hA : 2 * l * (y1 - l * x1) + (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2)) = 0)
    (hB : (y1 - l * x1) ^ 2 - 31629376 - x1 * x2 * (l ^ 2 - x1 - x2) = 0) :
    kapY p y1 + kapY p y2 + kapY p (l * ((l ^ 2 - x1 - x2) - x1) + y1) = 0 := by
  have h3 : (l * ((l ^ 2 - x1 - x2) - x1) + y1) ^ 2 = (l ^ 2 - x1 - x2) ^ 3 + 31629376 := by
    linear_combination (l ^ 2 - x1 - x2) * hA + hB
  -- a point of the line with `y = ±c` has `x = 0`, hence `y = y₁ − l x₁`
  have onl : ∀ x y : ℚ, y ^ 2 = x ^ 3 + 31629376 → y = l * (x - x1) + y1 →
      (y = 5624 ∨ y = -5624) → y = y1 - l * x1 := by
    intro x y hxy hline h
    have hx3 : x ^ 3 = 0 := by rcases h with rfl | rfl <;> linear_combination -hxy
    have hx0 : x = 0 := pow_eq_zero_iff (by norm_num) |>.mp hx3
    rw [hline, hx0]; ring
  have l1 := onl x1 y1 h1 (by ring)
  have l2 := onl x2 y2 h2 hl
  have l3 := onl _ _ h3 rfl
  set Y := l * ((l ^ 2 - x1 - x2) - x1) + y1 with hY
  by_cases H : y1 = 5624 ∨ y2 = 5624 ∨ Y = 5624
  · have hν : y1 - l * x1 = 5624 := by
      rcases H with h | h | h
      · rw [← l1 (Or.inl h), h]
      · rw [← l2 (Or.inl h), h]
      · rw [← l3 (Or.inl h), h]
    have n1 : y1 ≠ -5624 := fun h => by have := l1 (Or.inr h); linarith
    have n2 : y2 ≠ -5624 := fun h => by have := l2 (Or.inr h); linarith
    have n3 : Y ≠ -5624 := fun h => by have := l3 (Or.inr h); linarith
    have cube := cube_id (c := -5624) (by norm_num) hA hB
    rw [← hl, ← hY] at cube
    have cube' : (y1 + 5624) * (y2 + 5624) * (Y + 5624) = (y1 - l * x1 + 5624) ^ 3 := by
      linear_combination cube
    have s := val3 p cube' (fun h => n1 (by linarith)) (fun h => n2 (by linarith))
      (fun h => n3 (by linarith))
    rw [kapY_alt p h1 n1, kapY_alt p h2 n2, kapY_alt p h3 n3]
    linear_combination -s
  · push Not at H
    obtain ⟨n1, n2, n3⟩ := H
    have cube := cube_id (c := 5624) (by norm_num) hA hB
    rw [← hl, ← hY] at cube
    have s := val3 p cube (sub_ne_zero.mpr n1) (sub_ne_zero.mpr n2) (sub_ne_zero.mpr n3)
    unfold kapY
    rw [if_neg n1, if_neg n2, if_neg n3]
    exact s

/-- **`kap p` is additive.** -/
theorem kap_add (P Q : E6.Point) : kap p (P + Q) = kap p P + kap p Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show kap p (0 + 0) = kap p 0 + kap p 0
    rw [zero_add, kap_zero, zero_add]
  · show kap p (0 + _) = kap p 0 + _
    rw [zero_add, kap_zero, zero_add]
  · show kap p (_ + 0) = _ + kap p 0
    rw [add_zero, kap_zero, add_zero]
  have e1 := eqn6 h₁
  have e2 := eqn6 h₂
  by_cases hc : x₁ = x₂ ∧ y₁ = E6.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hc.1 hc.2, kap_zero, kap_some, kap_some, hc.2, negY6,
      kapY_neg p e2]
    ring
  rw [Affine.Point.add_some hc, kap_some, kap_some, kap_some]
  have hY : ∀ l : ℚ, E6.addY x₁ x₂ y₁ l = -(l * ((l ^ 2 - x₁ - x₂) - x₁) + y₁) := fun l => by
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve_a₁, curve_a₂,
      curve_a₃]
    ring
  rw [hY]
  generalize hl : E6.slope x₁ x₂ y₁ y₂ = l
  -- the line through the two points, and the vanishing of the two linear coefficients
  have key : y₂ = l * (x₂ - x₁) + y₁ ∧
      2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) + x₂ * (l ^ 2 - x₁ - x₂)) = 0 ∧
      (y₁ - l * x₁) ^ 2 - 31629376 - x₁ * x₂ * (l ^ 2 - x₁ - x₂) = 0 := by
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ = y₂ := by
        have h0 : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e1 - e2
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact absurd ⟨rfl, by rw [negY6]; linarith⟩ hc
      subst hy
      have hy0 : y₁ ≠ 0 := fun h => hc ⟨rfl, by rw [negY6, h, neg_zero]⟩
      have hs : l * (2 * y₁) = 3 * x₁ ^ 2 := by
        rw [← hl, Affine.slope_of_Y_ne rfl (fun h => hc ⟨rfl, h⟩), negY6]
        simp only [curve_a₁, curve_a₂, curve_a₄, mul_zero, zero_mul, add_zero, sub_zero]
        rw [show y₁ - -y₁ = 2 * y₁ by ring, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy0)]
      refine ⟨by ring, by linear_combination hs, ?_⟩
      linear_combination e1 - x₁ * hs
    · have hs : l * (x₁ - x₂) = y₁ - y₂ := by
        rw [← hl, Affine.slope_of_X_ne hx]
        field_simp [sub_ne_zero.mpr hx]
      have hline : y₂ = l * (x₂ - x₁) + y₁ := by linear_combination hs
      have i1 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂))) * x₁ +
          ((y₁ - l * x₁) ^ 2 - 31629376 - x₁ * x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
        linear_combination e1
      have i2 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂))) * x₂ +
          ((y₁ - l * x₁) ^ 2 - 31629376 - x₁ * x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
        linear_combination e2 - (y₂ + l * (x₂ - x₁) + y₁) * hline
      have hA : 2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
        have h0 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
            x₂ * (l ^ 2 - x₁ - x₂))) * (x₁ - x₂) = 0 := by linear_combination i1 - i2
        exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hx)
      exact ⟨hline, hA, by linear_combination i1 - x₁ * hA⟩
  obtain ⟨hline, hA, hB⟩ := key
  have h3 : (l * ((l ^ 2 - x₁ - x₂) - x₁) + y₁) ^ 2 = (l ^ 2 - x₁ - x₂) ^ 3 + 31629376 := by
    linear_combination (l ^ 2 - x₁ - x₂) * hA + hB
  have s := line_kap p e1 e2 hline hA hB
  rw [kapY_neg p h3]
  linear_combination -s

/-- The Kummer homomorphism `E(ℚ) → ℤ/3` at `p`. -/
def kappa : E6.Point →+ ZMod 3 := AddMonoidHom.mk' (kap p) (kap_add p)

lemma kappa_apply (P : E6.Point) : kappa p P = kap p P := rfl

end Prime

/-- **Support of the Kummer image.** `kap p = 0` for every prime `p ∉ {2, 19, 37}`. -/
theorem kap_eq_zero {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h19 : p ≠ 19) (h37 : p ≠ 37)
    (P : E6.Point) : kap p P = 0 := by
  have hv : padicValRat p 11248 = 0 := v2c_other h2 h19 h37
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  show kapY p y = 0
  unfold kapY
  split_ifs with hy
  · rw [hv]; simp
  · by_cases hx : x = 0
    · have hy' : y = -5624 := by
        have e := eqn6 h
        rw [hx] at e
        have h0 : (y - 5624) * (y + 5624) = 0 := by linear_combination e
        rcases mul_eq_zero.mp h0 with h1 | h1
        · exact absurd (by linarith) hy
        · linarith
      rw [hy', show (-5624 : ℚ) - 5624 = -11248 by norm_num, padicValRat.neg, hv]; simp
    · obtain ⟨k, hk⟩ := delta_val (eqn6 h) hx (by rw [hv]; exact dvd_zero 3)
      rw [hk]; push_cast; rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]

/-- The class value as an integer residue. -/
lemma val_kap {p : ℕ} [Fact p.Prime] {x y : ℚ} (h : E6.Nonsingular x y) (hy : y ≠ 5624) :
    ((kap p (.some x y h)).val : ℤ) = padicValRat p (y - 5624) % 3 := by
  rw [kap_some]; unfold kapY; rw [if_neg hy, ZMod.val_intCast]; rfl

/-- **The exact Kummer image.** For every affine point with `y ≠ c`,
`y − c = 2^{κ₂} 19^{κ₁₉} 37^{κ₁₅₁} U³`. -/
theorem kummer_exact {x y : ℚ} (h : E6.Nonsingular x y) (hy : y ≠ 5624) :
    ∃ U : ℚ, y - 5624 = 2 ^ (kap 2 (.some x y h)).val * 19 ^ (kap 19 (.some x y h)).val *
      37 ^ (kap 37 (.some x y h)).val * U ^ 3 := by
  set a := (kap 2 (.some x y h)).val with ha
  set b := (kap 19 (.some x y h)).val with hb
  set e := (kap 37 (.some x y h)).val with he
  have hA0 : y - 5624 ≠ 0 := sub_ne_zero.mpr hy
  have hd : (2 : ℚ) ^ a * 19 ^ b * 37 ^ e ≠ 0 := by positivity
  have va : (a : ℤ) = padicValRat 2 (y - 5624) % 3 := val_kap h hy
  have vb : (b : ℤ) = padicValRat 19 (y - 5624) % 3 := val_kap h hy
  have ve : (e : ℤ) = padicValRat 37 (y - 5624) % 3 := val_kap h hy
  -- valuations of the monomial
  have vmono : ∀ (p : ℕ) [Fact p.Prime], padicValRat p ((2 : ℚ) ^ a * 19 ^ b * 37 ^ e) =
      a * padicValRat p 2 + b * padicValRat p 19 + e * padicValRat p 37 := by
    intro p _
    rw [padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul (by positivity) (by positivity), padicValRat.pow, padicValRat.pow,
      padicValRat.pow]
  obtain ⟨U, hU⟩ := rat_cube (div_ne_zero hA0 hd) fun p hp => by
    have := Fact.mk hp
    rw [padicValRat.div hA0 hd, vmono p]
    by_cases h2 : p = 2
    · subst h2
      have e2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast (v_self (p := 2))
      have e19 : padicValRat 2 (19 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 2) (q := 19) (by norm_num))
      have e37 : padicValRat 2 (37 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 2) (q := 37) (by norm_num))
      rw [e2, e19, e37]
      omega
    by_cases h19 : p = 19
    · subst h19
      have e2 : padicValRat 19 (2 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 19) (q := 2) (by norm_num))
      have e19 : padicValRat 19 (19 : ℚ) = 1 := by exact_mod_cast (v_self (p := 19))
      have e37 : padicValRat 19 (37 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 19) (q := 37) (by norm_num))
      rw [e2, e19, e37]
      omega
    by_cases h37 : p = 37
    · subst h37
      have e2 : padicValRat 37 (2 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 37) (q := 2) (by norm_num))
      have e19 : padicValRat 37 (19 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 37) (q := 19) (by norm_num))
      have e37 : padicValRat 37 (37 : ℚ) = 1 := by exact_mod_cast (v_self (p := 37))
      rw [e2, e19, e37]
      omega
    have e2 : padicValRat p (2 : ℚ) = 0 := by exact_mod_cast (v_prime_other (q := 2) h2)
    have e19 : padicValRat p (19 : ℚ) = 0 := by exact_mod_cast (v_prime_other (q := 19) h19)
    have e37 : padicValRat p (37 : ℚ) = 0 := by exact_mod_cast (v_prime_other (q := 37) h37)
    rw [e2, e19, e37]
    have hv : padicValRat p 11248 = 0 := v2c_other h2 h19 h37
    by_cases hx : x = 0
    · have hy' : y = -5624 := by
        have e := eqn6 h
        rw [hx] at e
        have h0 : (y - 5624) * (y + 5624) = 0 := by linear_combination e
        rcases mul_eq_zero.mp h0 with h1 | h1
        · exact absurd (by linarith) hy
        · linarith
      rw [hy', show (-5624 : ℚ) - 5624 = -11248 by norm_num, padicValRat.neg, hv]
      simp
    · have := delta_val (eqn6 h) hx (by rw [hv]; exact dvd_zero 3)
      simpa using this
  exact ⟨U, by rw [← hU]; field_simp⟩

/-! ## The marked points -/

lemma pv296_2 : padicValNat 2 296 = 3 := by
  rw [show (296 : ℕ) = 2 ^ 3 * 37 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma pv296_37 : padicValNat 37 296 = 1 := by
  rw [show (296 : ℕ) = 37 * 8 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma pv296_19 : padicValNat 19 296 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)

/-- `κ(T6) = (2, 2, 2)`, the class of `1/11248`. -/
theorem kap_T : kap 2 T6 = 2 ∧ kap 19 T6 = 2 ∧ kap 37 T6 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> show kapY _ 5624 = 2 <;> unfold kapY <;> rw [if_pos rfl]
  · rw [v2c_2]; rfl
  · rw [v2c_19]; rfl
  · rw [v2c_37]; rfl

/-- `κ(P₁) = (0, 0, 1)`: `y − c = −296 = −2³·37`. -/
theorem kap_P1 : kap 2 P1 = 0 ∧ kap 19 P1 = 0 ∧ kap 37 P1 = 1 := by
  have hy : (5328 : ℚ) - 5624 = -296 := by norm_num
  have h2 : padicValRat 2 (296 : ℚ) = 3 := by
    have h := padicValRat.of_nat (p := 2) (n := 296); rw [pv296_2] at h; exact_mod_cast h
  have h19 : padicValRat 19 (296 : ℚ) = 0 := by
    have h := padicValRat.of_nat (p := 19) (n := 296); rw [pv296_19] at h; exact_mod_cast h
  have h37 : padicValRat 37 (296 : ℚ) = 1 := by
    have h := padicValRat.of_nat (p := 37) (n := 296); rw [pv296_37] at h; exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩ <;> show kapY _ 5328 = _ <;> unfold kapY <;>
    rw [if_neg (by norm_num), hy, padicValRat.neg]
  · rw [h2]; rfl
  · rw [h19]; rfl
  · rw [h37]; rfl

end OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent.delta_val
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent.cube_id
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent.line_kap
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent.kap_add
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent.kappa
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent.kap_eq_zero
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent.kummer_exact
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent.kap_T
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Descent.kap_P1
