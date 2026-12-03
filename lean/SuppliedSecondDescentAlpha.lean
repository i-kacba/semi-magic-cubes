import RectangleQuotientRank

/-!
# The 19/5 quotient: the rational half of the 3-isogeny descent

`E₂ : Y² = X³ + (15X + 7220)²` is the quotient curve of `RectangleQuotient.PositivePoint 19 5`
(`n = 5`, `m = 19`, `a = 3n = 15`, `b = 4nm² = 7220`, `2b = 14440 = 2³·5·19²`). This is the first
rectangle `3, 63, 231, 291` of the second supplied table (`SuppliedShapeExclusion.second_marks`).

The α-descent map is `U = Y + 15X + 7220`; in integral coordinates `u = y + z(15x + 7220z²)` and
`u·u' = x³`.

* `support_dvd`, `val_support`: away from `2, 5, 19` the valuation of `u` is a multiple of 3.
* `local_two`: the valuation of `u` at 2 is a multiple of 3.
* `local_seven`: at 7, where `E₂` has nodal reduction (`7 ∥ m² − n²`), `u` or `u'` is a nonzero
  cube mod 7.
* `int_class`: `u` is `1`, `2b` or `(2b)²` modulo cubes, written as `u = R³`, `u·1805² = R³` or
  `u·475² = R³` (`1805 = 5·19²`, `475 = 5²·19`).
* `alpha_class`: the same for rational points: `U = r³`, `14440 r³` or `14440² r³`.

The generic valuation and cube-character lemmas come from `RectangleQuotientRank`.
-/

namespace OMA.SemiMagicCubes.SuppliedSecondDescentAlpha

open RectangleQuotientRank

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-! ## Integral coordinates -/

/-- Every rational point is `(x/z², y/z³)` with `x, z` coprime and `z > 0`. -/
lemma integral_model {X Y : ℚ} (h : Y ^ 2 = X ^ 3 + (15 * X + 7220) ^ 2) :
    ∃ x y z : ℤ, 0 < z ∧ IsCoprime x z ∧ X = x / z ^ 2 ∧ Y = y / z ^ 3 := by
  have hXq := Rat.mul_den_eq_num X
  have hYq := Rat.mul_den_eq_num Y
  have key : Y.num ^ 2 * (X.den : ℤ) ^ 3
      = (Y.den : ℤ) ^ 2 * (X.num ^ 3 + X.den * (15 * X.num + 7220 * X.den) ^ 2) := by
    have : ((Y.num ^ 2 * (X.den : ℤ) ^ 3 : ℤ) : ℚ)
        = (((Y.den : ℤ) ^ 2 * (X.num ^ 3 + X.den * (15 * X.num + 7220 * X.den) ^ 2) : ℤ)
          : ℚ) := by
      push_cast
      rw [← hXq, ← hYq]
      linear_combination ((Y.den : ℚ) ^ 2 * (X.den : ℚ) ^ 3) * h
    exact_mod_cast this
  have hrs : IsCoprime Y.num (Y.den : ℤ) := Rat.isCoprime_num_den Y
  have hpq : IsCoprime X.num (X.den : ℤ) := Rat.isCoprime_num_den X
  have h1 : (Y.den : ℤ) ^ 2 ∣ (X.den : ℤ) ^ 3 :=
    (hrs.symm.pow).dvd_of_dvd_mul_left ⟨_, key⟩
  have h2 : (X.den : ℤ) ^ 3 ∣ (Y.den : ℤ) ^ 2 := by
    have hd : (X.den : ℤ) ^ 3 ∣ (Y.den : ℤ) ^ 2 *
        (X.num ^ 3 + X.den * (15 * X.num + 7220 * X.den) ^ 2) :=
      ⟨Y.num ^ 2, by rw [← key]; ring⟩
    have hc : IsCoprime ((X.den : ℤ) ^ 3)
        (X.num ^ 3 + X.den * (15 * X.num + 7220 * X.den) ^ 2) :=
      IsCoprime.pow_left (IsCoprime.add_mul_left_right_iff.mpr hpq.symm.pow_right)
    exact hc.dvd_of_dvd_mul_right hd
  have hsq : Y.den ^ 2 = X.den ^ 3 := by
    have := Int.dvd_antisymm (by positivity) (by positivity) h1 h2
    exact_mod_cast this
  obtain ⟨c, hcs, hcq⟩ :=
    Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow (by norm_num : Nat.Coprime 2 3) hsq
  have hc0 : 0 < c := Nat.pos_of_ne_zero (fun h0 => X.den_ne_zero (by rw [hcq, h0]; norm_num))
  refine ⟨X.num, Y.num, c, by exact_mod_cast hc0, ?_, ?_, ?_⟩
  · rw [hcq] at hpq
    push_cast at hpq
    exact (IsCoprime.pow_right_iff (by norm_num)).mp hpq
  · conv_lhs => rw [← Rat.num_div_den X]
    rw [hcq]; push_cast; ring
  · conv_lhs => rw [← Rat.num_div_den Y]
    rw [hcs]; push_cast; ring

lemma int_eq {X Y : ℚ} {x y z : ℤ} (hz : (z : ℚ) ≠ 0) (hX : X = x / z ^ 2) (hY : Y = y / z ^ 3)
    (h : Y ^ 2 = X ^ 3 + (15 * X + 7220) ^ 2) :
    y ^ 2 = x ^ 3 + z ^ 2 * (15 * x + 7220 * z ^ 2) ^ 2 := by
  have hx : (x : ℚ) = X * z ^ 2 := by rw [hX]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hz)).symm
  have hy : (y : ℚ) = Y * z ^ 3 := by rw [hY]; exact (div_mul_cancel₀ _ (pow_ne_zero 3 hz)).symm
  have : ((y ^ 2 : ℤ) : ℚ) = ((x ^ 3 + z ^ 2 * (15 * x + 7220 * z ^ 2) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hx, hy]
    linear_combination (z : ℚ) ^ 6 * h
  exact_mod_cast this

/-! ## The descent map in integral coordinates -/

section Curve

variable {x y z u u' : ℤ}

lemma prod_eq (hE : y ^ 2 = x ^ 3 + z ^ 2 * (15 * x + 7220 * z ^ 2) ^ 2)
    (hu : u = y + z * (15 * x + 7220 * z ^ 2))
    (hu' : u' = y - z * (15 * x + 7220 * z ^ 2)) : u * u' = x ^ 3 := by
  rw [hu, hu']
  linear_combination hE

/-- A prime dividing `u` and `u'` divides `2b = 14440`. -/
lemma support_dvd (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (15 * x + 7220 * z ^ 2) ^ 2)
    (hu : u = y + z * (15 * x + 7220 * z ^ 2))
    (hu' : u' = y - z * (15 * x + 7220 * z ^ 2))
    {p : ℕ} (hp : p.Prime) (h1 : (p : ℤ) ∣ u) (h2 : (p : ℤ) ∣ u') :
    (p : ℤ) ∣ 14440 := by
  have huu := prod_eq hE hu hu'
  have hx : (p : ℤ) ∣ x :=
    Int.Prime.dvd_pow' hp (by rw [← huu]; exact dvd_mul_of_dvd_left h1 _)
  have hz : ¬ (p : ℤ) ∣ z := fun hz => not_unit_of_prime hp (hxz.isUnit_of_dvd' hx hz)
  have hd : (p : ℤ) ∣ 2 * z * (15 * x + 7220 * z ^ 2) := by
    have := dvd_sub h1 h2
    rw [hu, hu'] at this
    have e : y + z * (15 * x + 7220 * z ^ 2) - (y - z * (15 * x + 7220 * z ^ 2)) =
        2 * z * (15 * x + 7220 * z ^ 2) := by ring
    rwa [e] at this
  rcases Int.Prime.dvd_mul' hp hd with h3 | h3
  · rcases Int.Prime.dvd_mul' hp h3 with h4 | h4
    · exact dvd_trans h4 ⟨7220, by norm_num⟩
    · exact absurd h4 hz
  · have h5 : (p : ℤ) ∣ 7220 * z ^ 2 := by
      have := dvd_sub h3 (dvd_mul_of_dvd_right hx 15)
      rwa [add_sub_cancel_left] at this
    rcases Int.Prime.dvd_mul' hp h5 with h6 | h6
    · exact dvd_trans h6 ⟨2, by norm_num⟩
    · exact absurd (Int.Prime.dvd_pow' hp h6) hz

lemma prime_dvd_2b {p : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ 14440) :
    p = 2 ∨ p = 5 ∨ p = 19 := by
  have h' : p ∣ 2 ^ 3 * 5 * 19 ^ 2 := by
    have e : (14440 : ℤ) = ((2 ^ 3 * 5 * 19 ^ 2 : ℕ) : ℤ) := by norm_num
    rw [e] at h
    exact_mod_cast h
  have hq : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hpq =>
    (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · exact Or.inl (hq 2 Nat.prime_two (hp.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl (hq 5 (by norm_num) h2))
  · exact Or.inr (Or.inr (hq 19 (by norm_num) (hp.dvd_of_dvd_pow h1)))

/-- Away from `2, 5, 19` the valuation of `u` is a multiple of three. -/
lemma val_support (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (15 * x + 7220 * z ^ 2) ^ 2)
    (hu : u = y + z * (15 * x + 7220 * z ^ 2))
    (hu' : u' = y - z * (15 * x + 7220 * z ^ 2))
    (hu0 : u ≠ 0) (hu'0 : u' ≠ 0) {p : ℕ} [hp : Fact p.Prime]
    (hS : ¬ (p = 2 ∨ p = 5 ∨ p = 19)) : 3 ∣ padicValInt p u := by
  have huu := prod_eq hE hu hu'
  by_cases h1 : (p : ℤ) ∣ u
  · have h2 : ¬ (p : ℤ) ∣ u' := fun h2 =>
      hS (prime_dvd_2b hp.out (support_dvd hxz hE hu hu' hp.out h1 h2))
    have := padicValInt.mul (p := p) hu0 hu'0
    rw [huu, val_pow, padicValInt.eq_zero_of_not_dvd h2] at this
    exact ⟨padicValInt p x, by omega⟩
  · rw [padicValInt.eq_zero_of_not_dvd h1]
    exact dvd_zero 3

/-- At 2: `u` is odd, or `u = 8w` or `u' = 8w` with `w` odd. -/
lemma local_two (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (15 * x + 7220 * z ^ 2) ^ 2)
    (hu : u = y + z * (15 * x + 7220 * z ^ 2))
    (hu' : u' = y - z * (15 * x + 7220 * z ^ 2)) :
    ¬ (2 : ℤ) ∣ u ∨ (∃ w, u = 8 * w ∧ ¬ (2 : ℤ) ∣ w) ∨ (∃ w, u' = 8 * w ∧ ¬ (2 : ℤ) ∣ w) := by
  have huu := prod_eq hE hu hu'
  by_cases hx : (2 : ℤ) ∣ x
  swap
  · left
    intro h
    exact hx (Int.prime_two.dvd_of_dvd_pow (n := 3) (by rw [← huu]; exact dvd_mul_of_dvd_left h _))
  have hz : ¬ (2 : ℤ) ∣ z := fun hz => Int.prime_two.not_isUnit (hxz.isUnit_of_dvd' hx hz)
  obtain ⟨c, rfl⟩ : ∃ c, z = 2 * c + 1 := ⟨z / 2, by omega⟩
  obtain ⟨x₁, rfl⟩ := hx
  by_cases hx1 : (2 : ℤ) ∣ x₁
  swap
  · exfalso
    obtain ⟨a, rfl⟩ : ∃ a, x₁ = 2 * a + 1 := ⟨x₁ / 2, by omega⟩
    have h16 := congrArg (Int.cast : ℤ → ZMod 16) hE
    push_cast at h16
    have key : ∀ A C Y : ZMod 16, Y ^ 2 ≠ (2 * (2 * A + 1)) ^ 3 + (2 * C + 1) ^ 2 *
        (15 * (2 * (2 * A + 1)) + 7220 * (2 * C + 1) ^ 2) ^ 2 := by decide +kernel
    exact key _ _ _ h16
  obtain ⟨x₂, rfl⟩ := hx1
  by_cases hx2 : (2 : ℤ) ∣ x₂
  swap
  · right; left
    obtain ⟨a, rfl⟩ : ∃ a, x₂ = 2 * a + 1 := ⟨x₂ / 2, by omega⟩
    obtain ⟨e, he⟩ : ∃ e : ℤ, e = 15 * a + 1805 * (2 * c ^ 2 + 2 * c) + 910 := ⟨_, rfl⟩
    have hE' : y ^ 2 = 8 ^ 2 * ((2 * a + 1) ^ 3 + (2 * c + 1) ^ 2 * e ^ 2) := by
      rw [hE, he]; ring
    obtain ⟨y₁, rfl⟩ : (8 : ℤ) ∣ y := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_, hE'⟩
    have hy1 : y₁ ^ 2 = (2 * a + 1) ^ 3 + (2 * c + 1) ^ 2 * e ^ 2 := by
      have h64 : (8 : ℤ) ^ 2 * y₁ ^ 2 = 8 ^ 2 * ((2 * a + 1) ^ 3 + (2 * c + 1) ^ 2 * e ^ 2) := by
        linear_combination hE'
      exact mul_left_cancel₀ (by norm_num) h64
    refine ⟨y₁ + (2 * c + 1) * e, by rw [hu, he]; ring, ?_⟩
    intro h
    have hodd : ¬ (2 : ℤ) ∣ (2 * a + 1) ^ 3 := fun h' => by
      have := Int.prime_two.dvd_of_dvd_pow h'
      omega
    apply hodd
    have : (2 * a + 1) ^ 3 = (y₁ + (2 * c + 1) * e) * (y₁ - (2 * c + 1) * e) := by
      linear_combination -hy1
    rw [this]
    exact dvd_mul_of_dvd_left h _
  · right
    obtain ⟨x₃, rfl⟩ := hx2
    obtain ⟨o, ho⟩ : ∃ o : ℤ, o = 30 * x₃ + 1805 * (2 * c + 1) ^ 2 := ⟨_, rfl⟩
    have hE' : y ^ 2 = 4 ^ 2 * (32 * x₃ ^ 3 + (2 * c + 1) ^ 2 * o ^ 2) := by
      rw [hE, ho]; ring
    obtain ⟨y₂, rfl⟩ : (4 : ℤ) ∣ y := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_, hE'⟩
    have hy2 : y₂ ^ 2 = 32 * x₃ ^ 3 + (2 * c + 1) ^ 2 * o ^ 2 := by
      have h16 : (4 : ℤ) ^ 2 * y₂ ^ 2 = 4 ^ 2 * (32 * x₃ ^ 3 + (2 * c + 1) ^ 2 * o ^ 2) := by
        linear_combination hE'
      exact mul_left_cancel₀ (by norm_num) h16
    obtain ⟨h, hh⟩ : ∃ h : ℤ, (2 * c + 1) * o = 2 * h + 1 :=
      ⟨30 * c * x₃ + 15 * x₃ + 1805 * (4 * c ^ 3 + 6 * c ^ 2 + 3 * c) + 902, by rw [ho]; ring⟩
    obtain ⟨k, hk⟩ : ∃ k, y₂ = 2 * k + 1 := by
      have : ¬ (2 : ℤ) ∣ y₂ := by
        rintro ⟨k, rfl⟩
        have : 4 * k ^ 2 = 32 * x₃ ^ 3 + 4 * h ^ 2 + 4 * h + 1 := by
          linear_combination hy2 + ((2 * c + 1) * o + 2 * h + 1) * hh
        omega
      exact ⟨y₂ / 2, by omega⟩
    have hsum : u = 8 * (k + h + 1) := by
      rw [hu]
      linear_combination (4 : ℤ) * hk + 4 * hh - 4 * (2 * c + 1) * ho
    have hdif : u' = 8 * (k - h) := by
      rw [hu']
      linear_combination (4 : ℤ) * hk - 4 * hh + 4 * (2 * c + 1) * ho
    by_cases hkh : (2 : ℤ) ∣ k + h + 1
    · right
      exact ⟨k - h, hdif, by omega⟩
    · left
      exact ⟨k + h + 1, hsum, hkh⟩

/-- At a prime `p` dividing `m² − n²` exactly once (here 7) the reduction is nodal with
`U ≡ (s + 5)³`, so `u` or `u'` is a nonzero cube mod `p`. -/
lemma local_nodal (p : ℕ) [hp : Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (h5 : (5 : ZMod p) ≠ 0)
    (hB : (7220 : ZMod p) = 4 * 5 ^ 3)
    (hF0 : (p : ℤ) ∣ 31718400) (hF1 : (p : ℤ) ∣ 201600)
    (hF0' : ¬ (p : ℤ) ^ 2 ∣ 31718400)
    (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (15 * x + 7220 * z ^ 2) ^ 2)
    (hu : u = y + z * (15 * x + 7220 * z ^ 2))
    (hu' : u' = y - z * (15 * x + 7220 * z ^ 2)) :
    (¬ (p : ℤ) ∣ u → ∃ w : ZMod p, (u : ZMod p) = w ^ 3) ∧
    ((p : ℤ) ∣ u → ¬ (p : ℤ) ∣ u' ∧ ∃ w : ZMod p, (u' : ZMod p) = w ^ 3) := by
  have dvd_iff : ∀ a : ℤ, (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 := fun a =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm
  have hEp := congrArg (Int.cast : ℤ → ZMod p) hE
  push_cast at hEp
  rw [hB] at hEp
  have hup : (u : ZMod p) = y + z * (15 * x + 4 * 5 ^ 3 * z ^ 2) := by
    rw [hu]; push_cast; rw [hB]
  have hu'p : (u' : ZMod p) = y - z * (15 * x + 4 * 5 ^ 3 * z ^ 2) := by
    rw [hu']; push_cast; rw [hB]
  by_cases hz : (p : ℤ) ∣ z
  · have hz0 : (z : ZMod p) = 0 := (dvd_iff z).mp hz
    have hx0 : (x : ZMod p) ≠ 0 := fun h =>
      not_unit_of_prime hp.out (hxz.isUnit_of_dvd' ((dvd_iff x).mpr h) hz)
    rw [hz0] at hEp hup
    have hyx : (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 := by linear_combination hEp
    have hy0 : (y : ZMod p) ≠ 0 := by
      intro h
      rw [h] at hyx
      apply hx0
      have : (x : ZMod p) ^ 3 = 0 := by rw [← hyx]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have huy : (u : ZMod p) = y := by rw [hup]; ring
    refine ⟨fun _ => ⟨(y : ZMod p) / x, ?_⟩,
      fun h => absurd ((dvd_iff u).mp h) (by rw [huy]; exact hy0)⟩
    rw [huy, div_pow, eq_div_iff (pow_ne_zero 3 hx0)]
    linear_combination (-(y : ZMod p)) * hyx
  · have hz0 : (z : ZMod p) ≠ 0 := fun h => hz ((dvd_iff z).mpr h)
    obtain ⟨X₀, hxX⟩ : ∃ X₀ : ZMod p, (x : ZMod p) = X₀ * (z : ZMod p) ^ 2 :=
      ⟨_, (div_mul_cancel₀ _ (pow_ne_zero 2 hz0)).symm⟩
    obtain ⟨Y₀, hyY⟩ : ∃ Y₀ : ZMod p, (y : ZMod p) = Y₀ * (z : ZMod p) ^ 3 :=
      ⟨_, (div_mul_cancel₀ _ (pow_ne_zero 3 hz0)).symm⟩
    have hcurve : Y₀ ^ 2 = (X₀ + 5 ^ 2) * (X₀ + 4 * 5 ^ 2) ^ 2 := by
      have h6 : ((z : ZMod p) ^ 6) * Y₀ ^ 2 =
          ((z : ZMod p) ^ 6) * ((X₀ + 5 ^ 2) * (X₀ + 4 * 5 ^ 2) ^ 2) := by
        rw [hxX, hyY] at hEp
        linear_combination hEp
      exact mul_left_cancel₀ (pow_ne_zero 6 hz0) h6
    by_cases hnode : X₀ + 4 * 5 ^ 2 = 0
    · exfalso
      have hdiv : (p : ℤ) ∣ x + 100 * z ^ 2 := by
        rw [dvd_iff]
        push_cast
        rw [hxX]
        linear_combination (z : ZMod p) ^ 2 * hnode
      obtain ⟨k, hk⟩ := hdiv
      have hx' : x = p * k - 100 * z ^ 2 := by linear_combination hk
      have hy2 : y ^ 2 = z ^ 6 * 31718400 + p * k * z ^ 4 * 201600
          + p ^ 2 * k ^ 2 * z ^ 2 * (-75) + p ^ 3 * k ^ 3 := by
        rw [hE, hx']; ring
      obtain ⟨f0, hf0⟩ := hF0
      obtain ⟨f1, hf1⟩ := hF1
      have hpy : (p : ℤ) ∣ y := Int.Prime.dvd_pow' hp.out
        ⟨z ^ 6 * f0 + p * k * z ^ 4 * f1 + p * k ^ 2 * z ^ 2 * (-75) + p ^ 2 * k ^ 3, by
          rw [hy2, hf0, hf1]; ring⟩
      obtain ⟨y', rfl⟩ := hpy
      have hp2 : (p : ℤ) ^ 2 ∣ z ^ 6 * 31718400 :=
        ⟨y' ^ 2 - k * z ^ 4 * f1 - k ^ 2 * z ^ 2 * (-75) - p * k ^ 3, by
          linear_combination (-1 : ℤ) * hy2 - (p : ℤ) * k * z ^ 4 * hf1⟩
      have hcop : IsCoprime ((p : ℤ) ^ 2) (z ^ 6) :=
        ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hz).pow
      exact hF0' (hcop.dvd_of_dvd_mul_left hp2)
    · obtain ⟨s, hYs⟩ : ∃ s, Y₀ = s * (X₀ + 4 * 5 ^ 2) :=
        ⟨_, (div_mul_cancel₀ _ hnode).symm⟩
      have hs2 : s ^ 2 = X₀ + 5 ^ 2 := by
        have h' : (X₀ + 4 * 5 ^ 2) ^ 2 * s ^ 2 = (X₀ + 4 * 5 ^ 2) ^ 2 * (X₀ + 5 ^ 2) := by
          rw [hYs] at hcurve
          linear_combination hcurve
        exact mul_left_cancel₀ (pow_ne_zero 2 hnode) h'
      have hX : X₀ = s ^ 2 - 5 ^ 2 := by linear_combination -hs2
      have hUs : (u : ZMod p) = ((z : ZMod p) * (s + 5)) ^ 3 := by
        rw [hup, hxX, hyY, hYs, hX]
        ring
      refine ⟨fun _ => ⟨_, hUs⟩, fun hdvd => ?_⟩
      have h0 : ((z : ZMod p) * (s + 5)) ^ 3 = 0 := by rw [← hUs]; exact (dvd_iff u).mp hdvd
      have hs5 : s = -5 := by
        have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h0
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hz0
        · linear_combination h
      have hu'U : (u' : ZMod p) = (-2 * 5 * (z : ZMod p)) ^ 3 := by
        rw [hu'p, hxX, hyY, hYs, hX, hs5]
        ring
      refine ⟨fun h => ?_, _, hu'U⟩
      have h0' : (-2 * 5 * (z : ZMod p)) ^ 3 = 0 := by rw [← hu'U]; exact (dvd_iff u').mp h
      have h' := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h0'
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) h5) hz0 h'

end Curve

/-! ## The class of `u` -/

/-- The valuations of `2^e₂ 5^e₅ 19^e₁₉`. -/
lemma val_d (q : ℕ) [Fact q.Prime] (e2 e5 e19 : ℕ) :
    padicValInt q (((2 : ℕ) : ℤ) ^ e2 * ((5 : ℕ) : ℤ) ^ e5 * ((19 : ℕ) : ℤ) ^ e19) =
      (if q = 2 then e2 else 0) + (if q = 5 then e5 else 0) + (if q = 19 then e19 else 0) := by
  simp (disch := positivity) only [padicValInt.mul, val_prime_pow Nat.prime_two,
    val_prime_pow (by norm_num : Nat.Prime 5), val_prime_pow (by norm_num : Nat.Prime 19)]

/-- The conditions at 2 and 7 leave exactly the classes `1, 2b, (2b)²`. -/
lemma classify : ∀ e2 e5 e19 : Fin 3, e2.val = 0 →
    ((2 : ZMod 7) ^ e2.val * 5 ^ e5.val * 19 ^ e19.val) ^ 2 = 1 →
    (e5.val = 0 ∧ e19.val = 0) ∨ (e5.val = 1 ∧ e19.val = 2) ∨ (e5.val = 2 ∧ e19.val = 1) := by
  decide

/-- The descent map `u = y + z(15x + 7220 z²)` lies in `{1, 2b, (2b)²}` modulo cubes. -/
theorem int_class {x y z : ℤ} (hx : x ≠ 0) (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (15 * x + 7220 * z ^ 2) ^ 2) :
    ∃ R : ℤ, y + z * (15 * x + 7220 * z ^ 2) = R ^ 3 ∨
      (y + z * (15 * x + 7220 * z ^ 2)) * 1805 ^ 2 = R ^ 3 ∨
      (y + z * (15 * x + 7220 * z ^ 2)) * 475 ^ 2 = R ^ 3 := by
  obtain ⟨u, hu⟩ : ∃ u, u = y + z * (15 * x + 7220 * z ^ 2) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = y - z * (15 * x + 7220 * z ^ 2) := ⟨_, rfl⟩
  rw [← hu]
  have huu := prod_eq hE hu hu'
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hu0 : u ≠ 0 := fun h => hx3 (by rw [← huu, h, zero_mul])
  have hu'0 : u' ≠ 0 := fun h => hx3 (by rw [← huu, h, mul_zero])
  obtain ⟨e2, he2⟩ : ∃ e, e = padicValInt 2 u % 3 := ⟨_, rfl⟩
  obtain ⟨e5, he5⟩ : ∃ e, e = padicValInt 5 u % 3 := ⟨_, rfl⟩
  obtain ⟨e19, he19⟩ : ∃ e, e = padicValInt 19 u % 3 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = ((2 : ℕ) : ℤ) ^ e2 * ((5 : ℕ) : ℤ) ^ e5 * ((19 : ℕ) : ℤ) ^ e19 :=
    ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; positivity
  -- `u d²` is a cube
  obtain ⟨R, hR⟩ : ∃ R : ℤ, u * d ^ 2 = R ^ 3 := by
    apply int_cube (mul_ne_zero hu0 (pow_ne_zero 2 hd0))
    intro q hq
    have := Fact.mk hq
    rw [padicValInt.mul hu0 (pow_ne_zero 2 hd0), val_pow, hd, val_d q e2 e5 e19]
    by_cases hS : q = 2 ∨ q = 5 ∨ q = 19
    · rcases hS with rfl | rfl | rfl <;> simp <;> omega
    · have h3 := val_support hxz hE hu hu' hu0 hu'0 hS
      simp only [not_or] at hS
      simp [hS.1, hS.2.1, hS.2.2, h3]
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hu0 (pow_ne_zero 2 hd0) (by rw [hR]; ring)
  obtain ⟨s, hs⟩ : ∃ s : ℤ, d * u' = s ^ 3 :=
    int_cube_of_mul hR0 (T := d * x) (by rw [← hR]; linear_combination d ^ 3 * huu)
  -- the conditions at 2 and 7
  have c2 : e2 = 0 := by
    rcases local_two hxz hE hu hu' with h | ⟨w, hw, hw2⟩ | ⟨w, hw, hw2⟩
    · rw [he2, padicValInt.eq_zero_of_not_dvd (by exact_mod_cast h)]
    · have := val_mul_pow (p := 2) 3 (m := w) (by exact_mod_cast hw2)
      rw [show ((2 : ℕ) : ℤ) ^ 3 * w = u by rw [hw]; push_cast; ring] at this
      omega
    · have h3 := val_mul_pow (p := 2) 3 (m := w) (by exact_mod_cast hw2)
      rw [show ((2 : ℕ) : ℤ) ^ 3 * w = u' by rw [hw]; push_cast; ring] at h3
      have hsum := padicValInt.mul (p := 2) hu0 hu'0
      rw [huu, val_pow, h3] at hsum
      omega
  have hnodal7 := local_nodal 7 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) hxz hE hu hu' (u := u) (u' := u')
  have hd7 : ¬ ((7 : ℕ) : ℤ) ∣ d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hd]
    push_cast
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
      (pow_ne_zero _ (by decide))
  have c7 := cube_char 7 2 (by norm_num) hd7 hR hs hnodal7.1 hnodal7.2
  rw [hd] at c7
  push_cast at c7
  have hlt : ∀ n : ℕ, n % 3 < 3 := fun n => Nat.mod_lt _ (by norm_num)
  have cls := classify ⟨e2, he2 ▸ hlt _⟩ ⟨e5, he5 ▸ hlt _⟩ ⟨e19, he19 ▸ hlt _⟩ c2 c7
  simp only at cls
  refine ⟨R, ?_⟩
  rcases cls with ⟨h5, h19⟩ | ⟨h5, h19⟩ | ⟨h5, h19⟩
  · left
    rw [← hR, hd, c2, h5, h19]
    norm_num
  · right; left
    rw [← hR, hd, c2, h5, h19]
    norm_num
  · right; right
    rw [← hR, hd, c2, h5, h19]
    norm_num

/-- The α-class of an affine rational point of `E₂` is `1`, `2b` or `(2b)²`. -/
theorem alpha_class {X Y : ℚ} (h : Y ^ 2 = X ^ 3 + (15 * X + 7220) ^ 2) (hX : X ≠ 0) :
    ∃ r : ℚ, Y + 15 * X + 7220 = r ^ 3 ∨ Y + 15 * X + 7220 = 14440 * r ^ 3 ∨
      Y + 15 * X + 7220 = 14440 ^ 2 * r ^ 3 := by
  obtain ⟨x, y, z, hz, hxz, hXx, hYy⟩ := integral_model h
  have hz0 : z ≠ 0 := hz.ne'
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz0
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hX
    rw [hXx]
    simp
  have hE := int_eq hzq hXx hYy h
  have hU : Y + 15 * X + 7220 = ((y + z * (15 * x + 7220 * z ^ 2) : ℤ) : ℚ) / (z : ℚ) ^ 3 := by
    rw [hXx, hYy, eq_div_iff (pow_ne_zero 3 hzq)]
    push_cast
    field_simp
    ring
  obtain ⟨R, hR | hR | hR⟩ := int_class hx0 hxz hE
  · refine ⟨(R : ℚ) / z, Or.inl ?_⟩
    have hRq : ((y + z * (15 * x + 7220 * z ^ 2) : ℤ) : ℚ) = (R : ℚ) ^ 3 := by exact_mod_cast hR
    rw [hU, hRq, div_pow]
  · refine ⟨(R : ℚ) / (2 * 1805 * z), Or.inr (Or.inl ?_)⟩
    have hRq : ((y + z * (15 * x + 7220 * z ^ 2) : ℤ) : ℚ) * 1805 ^ 2 = (R : ℚ) ^ 3 := by
      exact_mod_cast hR
    rw [hU, div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero 3 hzq)
      (pow_ne_zero 3 (mul_ne_zero (by norm_num) hzq))]
    linear_combination (8 * 1805 * (z : ℚ) ^ 3) * hRq
  · refine ⟨(R : ℚ) / (36100 * z), Or.inr (Or.inr ?_)⟩
    have hRq : ((y + z * (15 * x + 7220 * z ^ 2) : ℤ) : ℚ) * 475 ^ 2 = (R : ℚ) ^ 3 := by
      exact_mod_cast hR
    rw [hU, div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero 3 hzq)
      (pow_ne_zero 3 (mul_ne_zero (by norm_num) hzq))]
    linear_combination (14440 ^ 2 * (z : ℚ) ^ 3) * hRq

end OMA.SemiMagicCubes.SuppliedSecondDescentAlpha

#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentAlpha.local_two
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentAlpha.local_nodal
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentAlpha.int_class
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentAlpha.alpha_class
