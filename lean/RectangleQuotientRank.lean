import Mathlib

/-!
# The 64477/67 rectangle quotient: the rational half of the 3-isogeny descent

`E : Y² = X³ + (201 X + c)²`, `c = 4·67·64477² = 1114151985772`, is the quotient curve of the
rectangle ratio `64477/67`. It has `E(ℚ) = {O, (0, ±c)}`
([rectangle_quotient_rank.md](rectangle_quotient_rank.md)).

This file proves `x_eq_zero_of_hesse`: every rational point has `X = 0`, assuming
`HesseOnlyPoint`. That hypothesis says the 3-isogenous curve `E' = E/⟨(0,c)⟩`, in its Hesse model
`t³ − v³ − 402tvw = 2c·w³`, has only the rational point `(1:1:0)`.
`RectangleQuotientRankTermination.hesseOnlyPoint` proves it and states the unconditional versions.

Formalized here:

* `integral_model`: every rational point is `(x/z², y/z³)` with `gcd(x, z) = 1`.
* `int_class`: the descent map `U = Y + 201X + c` lies in `{1, 2c, (2c)²}` modulo cubes.
  - `val_support`: `U` is supported on `2, 7, 61, 67, 151` modulo cubes.
  - local lemmas at `2` (`local_two`), `19` and `2017` (`local_nodal`), and `67` (`local_67`).
  - `classify`: a `decide` over the 243 exponent vectors.
* `case_cube`, `case_D`, `case_D2`: in each class, a rational point of the Hesse cubic with
  `w ≠ 0` (`hesse_rat`).
-/

namespace OMA.SemiMagicCubes.RectangleQuotientRank

instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance fact_prime_67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩
instance fact_prime_2017 : Fact (Nat.Prime 2017) := ⟨by norm_num⟩

/-- The Hesse model `t³ − v³ − 402tvw = 2c·w³` of `E' = E/⟨(0,c)⟩` has only the rational point
`(1:1:0)`, i.e. `E'(ℚ) = {O'}`. Proved as `RectangleQuotientRankTermination.hesseOnlyPoint`. -/
def HesseOnlyPoint : Prop :=
  ∀ t v w : ℤ, t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3 → w = 0

/-! ## Rational points of the Hesse cubic -/

lemma num_den_mul (q : ℚ) (a b : ℕ) :
    ((q.num * a * b : ℤ) : ℚ) = ((q.den : ℚ) * a * b) * q := by
  have h := Rat.mul_den_eq_num q
  push_cast
  linear_combination (-((a : ℚ) * b)) * h

/-- `HesseOnlyPoint` for rational coordinates. -/
lemma hesse_rat (hH : HesseOnlyPoint) {t v w : ℚ}
    (h : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) : w = 0 := by
  have hN : ((t.den : ℚ) * v.den * w.den) ≠ 0 := by positivity
  obtain ⟨T, hT⟩ : ∃ T : ℤ, (T : ℚ) = ((t.den : ℚ) * v.den * w.den) * t :=
    ⟨_, num_den_mul t v.den w.den⟩
  obtain ⟨V, hV⟩ : ∃ V : ℤ, (V : ℚ) = ((t.den : ℚ) * v.den * w.den) * v :=
    ⟨v.num * t.den * w.den, by rw [num_den_mul]; ring⟩
  obtain ⟨W, hW⟩ : ∃ W : ℤ, (W : ℚ) = ((t.den : ℚ) * v.den * w.den) * w :=
    ⟨w.num * t.den * v.den, by rw [num_den_mul]; ring⟩
  have hint : T ^ 3 - V ^ 3 - 402 * T * V * W = 2228303971544 * W ^ 3 := by
    have : ((T ^ 3 - V ^ 3 - 402 * T * V * W : ℤ) : ℚ) = ((2228303971544 * W ^ 3 : ℤ) : ℚ) := by
      push_cast
      rw [hT, hV, hW]
      linear_combination ((t.den : ℚ) * v.den * w.den) ^ 3 * h
    exact_mod_cast this
  have hW0 := hH T V W hint
  rw [hW0, Int.cast_zero] at hW
  exact (mul_eq_zero.mp hW.symm).resolve_left hN

/-- The class `U = r³`: the point `(r, X/r, 1)` of the Hesse cubic. -/
lemma case_cube (hH : HesseOnlyPoint) {X Y r : ℚ}
    (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) (hX : X ≠ 0)
    (hr : Y + 201 * X + 1114151985772 = r ^ 3) : False := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 201 * X - 1114151985772) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  obtain ⟨v, rfl⟩ : ∃ v, X = v * r := ⟨X / r, (div_mul_cancel₀ X hr0).symm⟩
  have h1 := hesse_rat hH (t := r) (v := v) (w := 1) (by
    have key : r ^ 3 * (r ^ 3 - v ^ 3 - 402 * r * v * 1 - 2228303971544 * 1 ^ 3) = 0 := by
      linear_combination h - (Y + r ^ 3 - 201 * (v * r) - 1114151985772) * hr
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h0) hr0
    · linear_combination h0)
  exact one_ne_zero h1

/-- The class `U = 2c·r³`: the point `(r, 1, X/(2c·r))` of the Hesse cubic. -/
lemma case_D (hH : HesseOnlyPoint) {X Y r : ℚ}
    (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) (hX : X ≠ 0)
    (hr : Y + 201 * X + 1114151985772 = 2228303971544 * r ^ 3) : False := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 201 * X - 1114151985772) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hD : (2228303971544 : ℚ) * r ≠ 0 := mul_ne_zero (by norm_num) hr0
  obtain ⟨w, rfl⟩ : ∃ w, X = 2228303971544 * r * w :=
    ⟨X / (2228303971544 * r), by rw [mul_div_cancel₀ X hD]⟩
  have hw := hesse_rat hH (t := r) (v := 1) (w := w) (by
    have key : (2228303971544 : ℚ) ^ 2 * r ^ 3 *
        (r ^ 3 - 1 ^ 3 - 402 * r * 1 * w - 2228303971544 * w ^ 3) = 0 := by
      linear_combination h - (2228303971544 * r ^ 3 +
        (Y + 201 * (2228303971544 * r * w) + 1114151985772) - 2228303971544 -
        402 * (2228303971544 * r * w)) * hr
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd h0 (mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 3 hr0))
    · linear_combination h0)
  apply hX
  rw [hw]
  ring

/-- The class `U = (2c)²·r³` reduces to `case_D` for the point `(X, −Y)`. -/
lemma case_D2 (hH : HesseOnlyPoint) {X Y r : ℚ}
    (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) (hX : X ≠ 0)
    (hr : Y + 201 * X + 1114151985772 = 2228303971544 ^ 2 * r ^ 3) : False := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 201 * X - 1114151985772) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hDr : (2228303971544 : ℚ) ^ 2 * r ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 3 hr0)
  have key : (2228303971544 ^ 2 * r ^ 3) * (-Y + 201 * X + 1114151985772) = -X ^ 3 := by
    linear_combination (Y - 201 * X - 1114151985772) * hr - h
  apply case_D hH (Y := -Y) (r := -X / (2228303971544 * r)) (by rw [neg_sq]; exact h) hX
  have e : (2228303971544 : ℚ) * (-X / (2228303971544 * r)) ^ 3 =
      -X ^ 3 / (2228303971544 ^ 2 * r ^ 3) := by
    field_simp
  rw [e, eq_div_iff hDr]
  linear_combination key

/-! ## Integral coordinates -/

/-- Every rational point is `(x/z², y/z³)` with `x, z` coprime and `z > 0`. -/
lemma integral_model {X Y : ℚ} (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) :
    ∃ x y z : ℤ, 0 < z ∧ IsCoprime x z ∧ X = x / z ^ 2 ∧ Y = y / z ^ 3 := by
  have hXq := Rat.mul_den_eq_num X
  have hYq := Rat.mul_den_eq_num Y
  have key : Y.num ^ 2 * (X.den : ℤ) ^ 3
      = (Y.den : ℤ) ^ 2 * (X.num ^ 3 + X.den * (201 * X.num + 1114151985772 * X.den) ^ 2) := by
    have : ((Y.num ^ 2 * (X.den : ℤ) ^ 3 : ℤ) : ℚ)
        = (((Y.den : ℤ) ^ 2 * (X.num ^ 3 + X.den * (201 * X.num + 1114151985772 * X.den) ^ 2) : ℤ)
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
        (X.num ^ 3 + X.den * (201 * X.num + 1114151985772 * X.den) ^ 2) :=
      ⟨Y.num ^ 2, by rw [← key]; ring⟩
    have hc : IsCoprime ((X.den : ℤ) ^ 3)
        (X.num ^ 3 + X.den * (201 * X.num + 1114151985772 * X.den) ^ 2) :=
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
    (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) :
    y ^ 2 = x ^ 3 + z ^ 2 * (201 * x + 1114151985772 * z ^ 2) ^ 2 := by
  have hx : (x : ℚ) = X * z ^ 2 := by rw [hX]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hz)).symm
  have hy : (y : ℚ) = Y * z ^ 3 := by rw [hY]; exact (div_mul_cancel₀ _ (pow_ne_zero 3 hz)).symm
  have : ((y ^ 2 : ℤ) : ℚ) = ((x ^ 3 + z ^ 2 * (201 * x + 1114151985772 * z ^ 2) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hx, hy]
    linear_combination (z : ℚ) ^ 6 * h
  exact_mod_cast this

/-! ## Cubes and valuations -/

lemma nat_cube {a : ℕ} (ha : a ≠ 0) (h : ∀ p, 3 ∣ a.factorization p) : ∃ c : ℕ, a = c ^ 3 := by
  let f := a.factorization.mapRange (· / 3) (Nat.zero_div 3)
  refine ⟨f.prod (· ^ ·), ?_⟩
  have hf : ∀ p ∈ f.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  apply Nat.eq_of_factorization_eq ha (by simp [f])
  intro p
  rw [Nat.factorization_pow, Nat.prod_pow_factorization_eq_self hf]
  simp [f, Nat.mul_div_cancel' (h p)]

/-- An integer all of whose valuations are multiples of three is a cube. -/
lemma int_cube {n : ℤ} (hn : n ≠ 0) (h : ∀ p : ℕ, p.Prime → 3 ∣ padicValInt p n) :
    ∃ r : ℤ, n = r ^ 3 := by
  obtain ⟨c, hc⟩ := nat_cube (Int.natAbs_ne_zero.mpr hn) (fun p => by
    by_cases hp : p.Prime
    · rw [Nat.factorization_def _ hp]; exact h p hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact dvd_zero 3)
  rcases Int.natAbs_eq n with h1 | h1
  · exact ⟨c, by rw [h1, hc]; push_cast; ring⟩
  · exact ⟨-c, by rw [h1, hc]; push_cast; ring⟩

/-- An integer that is a rational cube is an integer cube. -/
lemma int_cube_of_mul {a R T : ℤ} (hR : R ≠ 0) (h : a * R ^ 3 = T ^ 3) :
    ∃ s : ℤ, a = s ^ 3 := by
  have hR' : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have hq3 : ((T : ℚ) / R) ^ 3 = a := by
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hR')]
    exact_mod_cast h.symm
  have hden : ((T : ℚ) / R).den = 1 := by
    have h1 : (((T : ℚ) / R) ^ 3).den = 1 := by rw [hq3]; exact Rat.den_intCast a
    rw [Rat.den_pow] at h1
    exact (Nat.pow_eq_one.mp h1).resolve_right (by norm_num)
  refine ⟨((T : ℚ) / R).num, ?_⟩
  have hnum : ((((T : ℚ) / R).num : ℤ) : ℚ) = (T : ℚ) / R := Rat.coe_int_num_of_den_eq_one hden
  have : ((((T : ℚ) / R).num ^ 3 : ℤ) : ℚ) = (a : ℚ) := by push_cast; rw [hnum, hq3]
  exact_mod_cast this.symm

lemma not_unit_of_prime {p : ℕ} (hp : p.Prime) : ¬ IsUnit (p : ℤ) := by
  rw [Int.isUnit_iff]
  rintro (h | h)
  · exact hp.ne_one (by exact_mod_cast h)
  · omega

lemma val_pow {p : ℕ} [Fact p.Prime] (x : ℤ) (n : ℕ) :
    padicValInt p (x ^ n) = n * padicValInt p x := by
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

lemma val_mul_pow {p : ℕ} [hp : Fact p.Prime] (k : ℕ) {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) :
    padicValInt p ((p : ℤ) ^ k * m) = k := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have hp0 : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [padicValInt.mul hp0 hm0, padicValInt.eq_zero_of_not_dvd hm, add_zero]
  simp [padicValInt, Int.natAbs_pow]

lemma val_prime_pow {q r : ℕ} [hq : Fact q.Prime] (hr : r.Prime) (e : ℕ) :
    padicValInt q ((r : ℤ) ^ e) = if q = r then e else 0 := by
  rw [val_pow]
  split_ifs with h
  · subst h
    rw [padicValInt_self, mul_one]
  · rw [padicValInt.eq_zero_of_not_dvd, mul_zero]
    intro hd
    have : q ∣ r := by exact_mod_cast hd
    exact h ((Nat.prime_dvd_prime_iff_eq hq.out hr).mp this)

/-- The valuations of `67^e₆₇ · 2^e₂ 7^e₇ 61^e₆₁ 151^e₁₅₁`. -/
lemma val_d (q : ℕ) [Fact q.Prime] (e2 e7 e61 e67 e151 : ℕ) :
    padicValInt q (((67 : ℕ) : ℤ) ^ e67 * (((2 : ℕ) : ℤ) ^ e2 * ((7 : ℕ) : ℤ) ^ e7 *
      ((61 : ℕ) : ℤ) ^ e61 * ((151 : ℕ) : ℤ) ^ e151)) =
      (if q = 67 then e67 else 0) + ((if q = 2 then e2 else 0) + (if q = 7 then e7 else 0) +
        (if q = 61 then e61 else 0) + (if q = 151 then e151 else 0)) := by
  simp (disch := positivity) only [padicValInt.mul,
    val_prime_pow (by norm_num : Nat.Prime 67), val_prime_pow Nat.prime_two,
    val_prime_pow (by norm_num : Nat.Prime 7), val_prime_pow (by norm_num : Nat.Prime 61),
    val_prime_pow (by norm_num : Nat.Prime 151)]

/-! ## Cube residues in `𝔽_p`, `p = 3k + 1` -/

lemma pow_k_of_cube {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : p - 1 = 3 * k) {a b w : ZMod p}
    (ha : a ≠ 0) (hw : w ≠ 0) (h : a * w ^ 3 = b ^ 3) : a ^ k = 1 := by
  have hb : b / w ≠ 0 := by
    intro hb
    rw [div_eq_zero_iff] at hb
    rcases hb with hb | hb
    · rw [hb] at h
      exact mul_ne_zero ha (pow_ne_zero 3 hw) (by rw [h]; ring)
    · exact hw hb
  have hab : a = (b / w) ^ 3 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 3 hw)]
    exact h
  rw [hab, ← pow_mul, ← hk]
  exact ZMod.pow_card_sub_one_eq_one hb

lemma pow_k_of_sq_cube {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : p - 1 = 3 * k) {a b w : ZMod p}
    (ha : a ≠ 0) (hw : w ≠ 0) (h : w ^ 3 * a ^ 2 = b ^ 3) : a ^ k = 1 := by
  have h2 : (a ^ 2) ^ k = 1 :=
    pow_k_of_cube hk (pow_ne_zero 2 ha) hw (by rw [mul_comm]; exact h)
  have h3 : a ^ (3 * k) = 1 := by rw [← hk]; exact ZMod.pow_card_sub_one_eq_one ha
  calc a ^ k = a ^ k * (a ^ 2) ^ k := by rw [h2, mul_one]
    _ = a ^ (3 * k) := by ring
    _ = 1 := h3

/-- At a prime `p ∤ d`, the local alternatives and `u d² = R³`, `d u' = s³` make `d` a cube. -/
lemma cube_char (p k : ℕ) [Fact p.Prime] (hk : p - 1 = 3 * k) {u u' d R s : ℤ}
    (hd : ¬ (p : ℤ) ∣ d) (hR : u * d ^ 2 = R ^ 3) (hs : d * u' = s ^ 3)
    (h1 : ¬ (p : ℤ) ∣ u → ∃ w : ZMod p, (u : ZMod p) = w ^ 3)
    (h2 : (p : ℤ) ∣ u → ¬ (p : ℤ) ∣ u' ∧ ∃ w : ZMod p, (u' : ZMod p) = w ^ 3) :
    (d : ZMod p) ^ k = 1 := by
  have dvd_iff : ∀ a : ℤ, (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 := fun a =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm
  have hd0 : (d : ZMod p) ≠ 0 := fun h => hd ((dvd_iff d).mpr h)
  by_cases hu : (p : ℤ) ∣ u
  · obtain ⟨hu', w, hw⟩ := h2 hu
    have hw0 : w ≠ 0 := by
      rintro rfl
      apply hu'
      rw [dvd_iff, hw]
      ring
    apply pow_k_of_cube hk hd0 hw0 (b := (s : ZMod p))
    have := congrArg (Int.cast : ℤ → ZMod p) hs
    push_cast at this
    rw [hw] at this
    exact this
  · obtain ⟨w, hw⟩ := h1 hu
    have hw0 : w ≠ 0 := by
      rintro rfl
      apply hu
      rw [dvd_iff, hw]
      ring
    apply pow_k_of_sq_cube hk hd0 hw0 (b := (R : ZMod p))
    have := congrArg (Int.cast : ℤ → ZMod p) hR
    push_cast at this
    rw [hw] at this
    exact this

/-! ## The curve in integral coordinates -/

section Curve

variable {x y z u u' : ℤ}

lemma prod_eq (hE : y ^ 2 = x ^ 3 + z ^ 2 * (201 * x + 1114151985772 * z ^ 2) ^ 2)
    (hu : u = y + z * (201 * x + 1114151985772 * z ^ 2))
    (hu' : u' = y - z * (201 * x + 1114151985772 * z ^ 2)) : u * u' = x ^ 3 := by
  rw [hu, hu']
  linear_combination hE

/-- A prime dividing `u` and `u'` divides `2c = 2228303971544`. -/
lemma support_dvd (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (201 * x + 1114151985772 * z ^ 2) ^ 2)
    (hu : u = y + z * (201 * x + 1114151985772 * z ^ 2))
    (hu' : u' = y - z * (201 * x + 1114151985772 * z ^ 2))
    {p : ℕ} (hp : p.Prime) (h1 : (p : ℤ) ∣ u) (h2 : (p : ℤ) ∣ u') :
    (p : ℤ) ∣ 2228303971544 := by
  have huu := prod_eq hE hu hu'
  have hx : (p : ℤ) ∣ x :=
    Int.Prime.dvd_pow' hp (by rw [← huu]; exact dvd_mul_of_dvd_left h1 _)
  have hz : ¬ (p : ℤ) ∣ z := fun hz => not_unit_of_prime hp (hxz.isUnit_of_dvd' hx hz)
  have hd : (p : ℤ) ∣ 2 * z * (201 * x + 1114151985772 * z ^ 2) := by
    have := dvd_sub h1 h2
    rw [hu, hu'] at this
    have e : y + z * (201 * x + 1114151985772 * z ^ 2) -
        (y - z * (201 * x + 1114151985772 * z ^ 2)) =
        2 * z * (201 * x + 1114151985772 * z ^ 2) := by ring
    rwa [e] at this
  rcases Int.Prime.dvd_mul' hp hd with h3 | h3
  · rcases Int.Prime.dvd_mul' hp h3 with h4 | h4
    · exact dvd_trans h4 ⟨1114151985772, by norm_num⟩
    · exact absurd h4 hz
  · have h5 : (p : ℤ) ∣ 1114151985772 * z ^ 2 := by
      have := dvd_sub h3 (dvd_mul_of_dvd_right hx 201)
      rwa [add_sub_cancel_left] at this
    rcases Int.Prime.dvd_mul' hp h5 with h6 | h6
    · exact dvd_trans h6 ⟨2, by norm_num⟩
    · exact absurd (Int.Prime.dvd_pow' hp h6) hz

lemma prime_dvd_2c {p : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ 2228303971544) :
    p = 2 ∨ p = 7 ∨ p = 61 ∨ p = 67 ∨ p = 151 := by
  have h' : p ∣ 2 ^ 3 * 7 ^ 2 * 61 ^ 2 * 67 * 151 ^ 2 := by
    have e : (2228303971544 : ℤ) = ((2 ^ 3 * 7 ^ 2 * 61 ^ 2 * 67 * 151 ^ 2 : ℕ) : ℤ) := by norm_num
    rw [e] at h
    exact_mod_cast h
  have hq : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hpq =>
    (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
        · exact Or.inl (hq 2 Nat.prime_two (hp.dvd_of_dvd_pow h4))
        · exact Or.inr (Or.inl (hq 7 (by norm_num) (hp.dvd_of_dvd_pow h4)))
      · exact Or.inr (Or.inr (Or.inl (hq 61 (by norm_num) (hp.dvd_of_dvd_pow h3))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hq 67 (by norm_num) h2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hq 151 (by norm_num) (hp.dvd_of_dvd_pow h1)))))

/-- Away from `2, 7, 61, 67, 151` the valuation of `u` is a multiple of three. -/
lemma val_support (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (201 * x + 1114151985772 * z ^ 2) ^ 2)
    (hu : u = y + z * (201 * x + 1114151985772 * z ^ 2))
    (hu' : u' = y - z * (201 * x + 1114151985772 * z ^ 2))
    (hu0 : u ≠ 0) (hu'0 : u' ≠ 0) {p : ℕ} [hp : Fact p.Prime]
    (hS : ¬ (p = 2 ∨ p = 7 ∨ p = 61 ∨ p = 67 ∨ p = 151)) : 3 ∣ padicValInt p u := by
  have huu := prod_eq hE hu hu'
  by_cases h1 : (p : ℤ) ∣ u
  · have h2 : ¬ (p : ℤ) ∣ u' := fun h2 =>
      hS (prime_dvd_2c hp.out (support_dvd hxz hE hu hu' hp.out h1 h2))
    have := padicValInt.mul (p := p) hu0 hu'0
    rw [huu, val_pow, padicValInt.eq_zero_of_not_dvd h2] at this
    exact ⟨padicValInt p x, by omega⟩
  · rw [padicValInt.eq_zero_of_not_dvd h1]
    exact dvd_zero 3

/-- At 2: `u` is odd, or `u = 8w` or `u' = 8w` with `w` odd. -/
lemma local_two (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (201 * x + 1114151985772 * z ^ 2) ^ 2)
    (hu : u = y + z * (201 * x + 1114151985772 * z ^ 2))
    (hu' : u' = y - z * (201 * x + 1114151985772 * z ^ 2)) :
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
        (201 * (2 * (2 * A + 1)) + 1114151985772 * (2 * C + 1) ^ 2) ^ 2 := by decide +kernel
    exact key _ _ _ h16
  obtain ⟨x₂, rfl⟩ := hx1
  by_cases hx2 : (2 : ℤ) ∣ x₂
  swap
  · right; left
    obtain ⟨a, rfl⟩ : ∃ a, x₂ = 2 * a + 1 := ⟨x₂ / 2, by omega⟩
    obtain ⟨e, he⟩ : ∃ e : ℤ, e = 201 * a + 278537996443 * (2 * c ^ 2 + 2 * c) + 139268998322 :=
      ⟨_, rfl⟩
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
    obtain ⟨o, ho⟩ : ∃ o : ℤ, o = 402 * x₃ + 278537996443 * (2 * c + 1) ^ 2 := ⟨_, rfl⟩
    have hE' : y ^ 2 = 4 ^ 2 * (32 * x₃ ^ 3 + (2 * c + 1) ^ 2 * o ^ 2) := by
      rw [hE, ho]; ring
    obtain ⟨y₂, rfl⟩ : (4 : ℤ) ∣ y := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_, hE'⟩
    have hy2 : y₂ ^ 2 = 32 * x₃ ^ 3 + (2 * c + 1) ^ 2 * o ^ 2 := by
      have h16 : (4 : ℤ) ^ 2 * y₂ ^ 2 = 4 ^ 2 * (32 * x₃ ^ 3 + (2 * c + 1) ^ 2 * o ^ 2) := by
        linear_combination hE'
      exact mul_left_cancel₀ (by norm_num) h16
    obtain ⟨h, hh⟩ : ∃ h : ℤ, (2 * c + 1) * o = 2 * h + 1 :=
      ⟨402 * c * x₃ + 201 * x₃ + 278537996443 * (4 * c ^ 3 + 6 * c ^ 2 + 3 * c) + 139268998221,
        by rw [ho]; ring⟩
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

/-- At 67: `u` is a unit cube, or `67 ∥ u` with `u/67 ≡ 8m² · cube`, or `67 ∥ u'` with
`u'/67 ≡ −8m² · cube`. Here `8m² ≡ 11 (mod 67)`. -/
lemma local_67 (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (201 * x + 1114151985772 * z ^ 2) ^ 2)
    (hu : u = y + z * (201 * x + 1114151985772 * z ^ 2))
    (hu' : u' = y - z * (201 * x + 1114151985772 * z ^ 2)) :
    (¬ (67 : ℤ) ∣ u ∧ ∃ w : ZMod 67, (u : ZMod 67) = w ^ 3) ∨
    (∃ v, u = 67 * v ∧ ¬ (67 : ℤ) ∣ v ∧ ∃ w : ZMod 67, (v : ZMod 67) = 11 * w ^ 3) ∨
    (∃ v, u' = 67 * v ∧ ¬ (67 : ℤ) ∣ v ∧ ∃ w : ZMod 67, (v : ZMod 67) = -11 * w ^ 3) := by
  have hp67 : Prime (67 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have dvd_iff : ∀ a : ℤ, (67 : ℤ) ∣ a ↔ (a : ZMod 67) = 0 := fun a => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 67).symm
    exact_mod_cast this
  have e201 : (201 : ZMod 67) = 0 := by decide
  have eB : (1114151985772 : ZMod 67) = 0 := by decide
  have e39 : (16629134116 : ZMod 67) = 39 := by decide
  have e67 : (67 : ZMod 67) = 0 := by decide
  by_cases hx : (67 : ℤ) ∣ x
  · have hz : ¬ (67 : ℤ) ∣ z := fun hz => hp67.not_isUnit (hxz.isUnit_of_dvd' hx hz)
    obtain ⟨x₁, rfl⟩ := hx
    have hE' : y ^ 2 = 67 ^ 2 * (67 * x₁ ^ 3 + z ^ 2 * (201 * x₁ + 16629134116 * z ^ 2) ^ 2) := by
      rw [hE]; ring
    obtain ⟨y₁, rfl⟩ : (67 : ℤ) ∣ y := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_, hE'⟩
    have hE1 : y₁ ^ 2 = 67 * x₁ ^ 3 + z ^ 2 * (201 * x₁ + 16629134116 * z ^ 2) ^ 2 := by
      have h' : (67 : ℤ) ^ 2 * y₁ ^ 2 =
          67 ^ 2 * (67 * x₁ ^ 3 + z ^ 2 * (201 * x₁ + 16629134116 * z ^ 2) ^ 2) := by
        linear_combination hE'
      exact mul_left_cancel₀ (by norm_num) h'
    have hz0 : (z : ZMod 67) ≠ 0 := fun h => hz ((dvd_iff z).mpr h)
    have h67 := congrArg (Int.cast : ℤ → ZMod 67) hE1
    push_cast at h67
    rw [e67, e201, e39] at h67
    have hfac : ((y₁ : ZMod 67) - 39 * (z : ZMod 67) ^ 3) *
        ((y₁ : ZMod 67) + 39 * (z : ZMod 67) ^ 3) = 0 := by
      linear_combination h67
    rcases mul_eq_zero.mp hfac with h | h
    · right; left
      have hv : (((y₁ + z * (201 * x₁ + 16629134116 * z ^ 2)) : ℤ) : ZMod 67) =
          11 * (z : ZMod 67) ^ 3 := by
        push_cast
        rw [e201, e39]
        linear_combination h + (z : ZMod 67) ^ 3 * e67
      refine ⟨y₁ + z * (201 * x₁ + 16629134116 * z ^ 2), by rw [hu]; ring, ?_, z, hv⟩
      rw [dvd_iff, hv]
      exact mul_ne_zero (by decide) (pow_ne_zero _ hz0)
    · right; right
      have hv : (((y₁ - z * (201 * x₁ + 16629134116 * z ^ 2)) : ℤ) : ZMod 67) =
          -11 * (z : ZMod 67) ^ 3 := by
        push_cast
        rw [e201, e39]
        linear_combination h - (z : ZMod 67) ^ 3 * e67
      refine ⟨y₁ - z * (201 * x₁ + 16629134116 * z ^ 2), by rw [hu']; ring, ?_, z, hv⟩
      rw [dvd_iff, hv]
      exact mul_ne_zero (by decide) (pow_ne_zero _ hz0)
  · left
    have hx0 : (x : ZMod 67) ≠ 0 := fun h => hx ((dvd_iff x).mpr h)
    have h67 := congrArg (Int.cast : ℤ → ZMod 67) hE
    push_cast at h67
    rw [e201, eB] at h67
    have hyx : (y : ZMod 67) ^ 2 = (x : ZMod 67) ^ 3 := by linear_combination h67
    have hy0 : (y : ZMod 67) ≠ 0 := by
      intro h
      rw [h] at hyx
      apply hx0
      have : (x : ZMod 67) ^ 3 = 0 := by rw [← hyx]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have huy : (u : ZMod 67) = y := by
      rw [hu]
      push_cast
      rw [e201, eB]
      ring
    refine ⟨fun h => hy0 (by rw [← huy]; exact (dvd_iff u).mp h), (y : ZMod 67) / x, ?_⟩
    rw [huy, div_pow, eq_div_iff (pow_ne_zero 3 hx0)]
    linear_combination (-(y : ZMod 67)) * hyx

/-- At a prime `p` dividing `m² − n²` exactly once (here 19 and 2017) the reduction is nodal with
`U ≡ (s + 67)³`, so `u` or `u'` is a nonzero cube mod `p`. -/
lemma local_nodal (p : ℕ) [hp : Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (h67 : (67 : ZMod p) ≠ 0)
    (hB : (1114151985772 : ZMod p) = 4 * 67 ^ 3)
    (hF0 : (p : ℤ) ∣ 1241326605110278839152640) (hF1 : (p : ℤ) ∣ 447888614653440)
    (hF0' : ¬ (p : ℤ) ^ 2 ∣ 1241326605110278839152640)
    (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (201 * x + 1114151985772 * z ^ 2) ^ 2)
    (hu : u = y + z * (201 * x + 1114151985772 * z ^ 2))
    (hu' : u' = y - z * (201 * x + 1114151985772 * z ^ 2)) :
    (¬ (p : ℤ) ∣ u → ∃ w : ZMod p, (u : ZMod p) = w ^ 3) ∧
    ((p : ℤ) ∣ u → ¬ (p : ℤ) ∣ u' ∧ ∃ w : ZMod p, (u' : ZMod p) = w ^ 3) := by
  have dvd_iff : ∀ a : ℤ, (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 := fun a =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm
  have hEp := congrArg (Int.cast : ℤ → ZMod p) hE
  push_cast at hEp
  rw [hB] at hEp
  have hup : (u : ZMod p) = y + z * (201 * x + 4 * 67 ^ 3 * z ^ 2) := by
    rw [hu]; push_cast; rw [hB]
  have hu'p : (u' : ZMod p) = y - z * (201 * x + 4 * 67 ^ 3 * z ^ 2) := by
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
    have hcurve : Y₀ ^ 2 = (X₀ + 67 ^ 2) * (X₀ + 4 * 67 ^ 2) ^ 2 := by
      have h6 : ((z : ZMod p) ^ 6) * Y₀ ^ 2 =
          ((z : ZMod p) ^ 6) * ((X₀ + 67 ^ 2) * (X₀ + 4 * 67 ^ 2) ^ 2) := by
        rw [hxX, hyY] at hEp
        linear_combination hEp
      exact mul_left_cancel₀ (pow_ne_zero 6 hz0) h6
    by_cases hnode : X₀ + 4 * 67 ^ 2 = 0
    · exfalso
      have hdiv : (p : ℤ) ∣ x + 17956 * z ^ 2 := by
        rw [dvd_iff]
        push_cast
        rw [hxX]
        linear_combination (z : ZMod p) ^ 2 * hnode
      obtain ⟨k, hk⟩ := hdiv
      have hx' : x = p * k - 17956 * z ^ 2 := by linear_combination hk
      have hy2 : y ^ 2 = z ^ 6 * 1241326605110278839152640 + p * k * z ^ 4 * 447888614653440
          + p ^ 2 * k ^ 2 * z ^ 2 * (-13467) + p ^ 3 * k ^ 3 := by
        rw [hE, hx']; ring
      obtain ⟨f0, hf0⟩ := hF0
      obtain ⟨f1, hf1⟩ := hF1
      have hpy : (p : ℤ) ∣ y := Int.Prime.dvd_pow' hp.out
        ⟨z ^ 6 * f0 + p * k * z ^ 4 * f1 + p * k ^ 2 * z ^ 2 * (-13467) + p ^ 2 * k ^ 3, by
          rw [hy2, hf0, hf1]; ring⟩
      obtain ⟨y', rfl⟩ := hpy
      have hp2 : (p : ℤ) ^ 2 ∣ z ^ 6 * 1241326605110278839152640 :=
        ⟨y' ^ 2 - k * z ^ 4 * f1 - k ^ 2 * z ^ 2 * (-13467) - p * k ^ 3, by
          linear_combination (-1 : ℤ) * hy2 - (p : ℤ) * k * z ^ 4 * hf1⟩
      have hcop : IsCoprime ((p : ℤ) ^ 2) (z ^ 6) :=
        ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hz).pow
      exact hF0' (hcop.dvd_of_dvd_mul_left hp2)
    · obtain ⟨s, hYs⟩ : ∃ s, Y₀ = s * (X₀ + 4 * 67 ^ 2) :=
        ⟨_, (div_mul_cancel₀ _ hnode).symm⟩
      have hs2 : s ^ 2 = X₀ + 67 ^ 2 := by
        have h' : (X₀ + 4 * 67 ^ 2) ^ 2 * s ^ 2 = (X₀ + 4 * 67 ^ 2) ^ 2 * (X₀ + 67 ^ 2) := by
          rw [hYs] at hcurve
          linear_combination hcurve
        exact mul_left_cancel₀ (pow_ne_zero 2 hnode) h'
      have hX : X₀ = s ^ 2 - 67 ^ 2 := by linear_combination -hs2
      have hUs : (u : ZMod p) = ((z : ZMod p) * (s + 67)) ^ 3 := by
        rw [hup, hxX, hyY, hYs, hX]
        ring
      refine ⟨fun _ => ⟨_, hUs⟩, fun hdvd => ?_⟩
      have h0 : ((z : ZMod p) * (s + 67)) ^ 3 = 0 := by rw [← hUs]; exact (dvd_iff u).mp hdvd
      have hs67 : s = -67 := by
        have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h0
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hz0
        · linear_combination h
      have hu'U : (u' : ZMod p) = (-2 * 67 * (z : ZMod p)) ^ 3 := by
        rw [hu'p, hxX, hyY, hYs, hX, hs67]
        ring
      refine ⟨fun h => ?_, _, hu'U⟩
      have h0' : (-2 * 67 * (z : ZMod p)) ^ 3 = 0 := by rw [← hu'U]; exact (dvd_iff u').mp h
      have h' := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h0'
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) h67) hz0 h'

end Curve

/-- The 67-adic class: exponent `e₆₇` of `67` in `d = 67^e₆₇ d'` against the cube class of `d'`. -/
lemma cube_char_67 {u u' x d' R s : ℤ} (hu0 : u ≠ 0) (hu'0 : u' ≠ 0) (huu : u * u' = x ^ 3)
    (hd' : ¬ (67 : ℤ) ∣ d')
    (hR : u * (67 ^ (padicValInt 67 u % 3) * d') ^ 2 = R ^ 3)
    (hs : (67 ^ (padicValInt 67 u % 3) * d') * u' = s ^ 3)
    (hloc : (¬ (67 : ℤ) ∣ u ∧ ∃ w : ZMod 67, (u : ZMod 67) = w ^ 3) ∨
      (∃ v, u = 67 * v ∧ ¬ (67 : ℤ) ∣ v ∧ ∃ w : ZMod 67, (v : ZMod 67) = 11 * w ^ 3) ∨
      (∃ v, u' = 67 * v ∧ ¬ (67 : ℤ) ∣ v ∧ ∃ w : ZMod 67, (v : ZMod 67) = -11 * w ^ 3)) :
    (padicValInt 67 u % 3 = 0 ∧ (d' : ZMod 67) ^ 22 = 1) ∨
    (padicValInt 67 u % 3 = 1 ∧ (11 * (d' : ZMod 67) ^ 2) ^ 22 = 1) ∨
    (padicValInt 67 u % 3 = 2 ∧ (11 * (d' : ZMod 67)) ^ 22 = 1) := by
  have hp67 : Prime (67 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have dvd_iff : ∀ a : ℤ, (67 : ℤ) ∣ a ↔ (a : ZMod 67) = 0 := fun a => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 67).symm
    exact_mod_cast this
  have hd0 : (d' : ZMod 67) ≠ 0 := fun h => hd' ((dvd_iff d').mpr h)
  have hk : 67 - 1 = 3 * 22 := by norm_num
  rcases hloc with ⟨hu, w, hw⟩ | ⟨v, rfl, hv, w, hw⟩ | ⟨v, rfl, hv, w, hw⟩
  · have he : padicValInt 67 u = 0 := padicValInt.eq_zero_of_not_dvd (by exact_mod_cast hu)
    have he' : padicValInt 67 u % 3 = 0 := by omega
    rw [he', pow_zero, one_mul] at hR
    left
    refine ⟨he', ?_⟩
    have hw0 : w ≠ 0 := by rintro rfl; apply hu; rw [dvd_iff, hw]; ring
    apply pow_k_of_sq_cube hk hd0 hw0 (b := (R : ZMod 67))
    have := congrArg (Int.cast : ℤ → ZMod 67) hR
    push_cast at this
    rw [hw] at this
    exact this
  · have he : padicValInt 67 (67 * v) = 1 := by
      have := val_mul_pow (p := 67) 1 (m := v) (by exact_mod_cast hv)
      simpa using this
    have he' : padicValInt 67 (67 * v) % 3 = 1 := by omega
    rw [he', pow_one] at hR
    right; left
    refine ⟨he', ?_⟩
    have hR3 : (67 : ℤ) ∣ R :=
      hp67.dvd_of_dvd_pow (n := 3) ⟨67 ^ 2 * v * d' ^ 2, by rw [← hR]; ring⟩
    obtain ⟨R₁, rfl⟩ := hR3
    have hR1 : v * d' ^ 2 = R₁ ^ 3 := by
      have h' : (67 : ℤ) ^ 3 * (v * d' ^ 2) = 67 ^ 3 * R₁ ^ 3 := by linear_combination hR
      exact mul_left_cancel₀ (by norm_num) h'
    have hw0 : w ≠ 0 := by rintro rfl; apply hv; rw [dvd_iff, hw]; ring
    apply pow_k_of_cube hk (mul_ne_zero (by decide) (pow_ne_zero 2 hd0)) hw0
      (b := (R₁ : ZMod 67))
    have := congrArg (Int.cast : ℤ → ZMod 67) hR1
    push_cast at this
    rw [hw] at this
    linear_combination this
  · have hv' : padicValInt 67 (67 * v) = 1 := by
      have := val_mul_pow (p := 67) 1 (m := v) (by exact_mod_cast hv)
      simpa using this
    have hsum : padicValInt 67 u + padicValInt 67 (67 * v) = 3 * padicValInt 67 x := by
      rw [← padicValInt.mul hu0 hu'0, huu, val_pow]
    rw [hv'] at hsum
    have he : padicValInt 67 u % 3 = 2 := by omega
    rw [he] at hs
    right; right
    refine ⟨he, ?_⟩
    have hs3 : (67 : ℤ) ∣ s :=
      hp67.dvd_of_dvd_pow (n := 3) ⟨67 ^ 2 * d' * v, by rw [← hs]; ring⟩
    obtain ⟨s₁, rfl⟩ := hs3
    have hs1 : d' * v = s₁ ^ 3 := by
      have h' : (67 : ℤ) ^ 3 * (d' * v) = 67 ^ 3 * s₁ ^ 3 := by linear_combination hs
      exact mul_left_cancel₀ (by norm_num) h'
    have hw0 : w ≠ 0 := by rintro rfl; apply hv; rw [dvd_iff, hw]; ring
    have key : (-(11 * (d' : ZMod 67))) ^ 22 = 1 := by
      apply pow_k_of_cube hk (neg_ne_zero.mpr (mul_ne_zero (by decide) hd0)) hw0
        (b := (s₁ : ZMod 67))
      have := congrArg (Int.cast : ℤ → ZMod 67) hs1
      push_cast at this
      rw [hw] at this
      linear_combination this
    rwa [Even.neg_pow (by decide)] at key

lemma pow_split {M : Type*} [CommRing M] (a b c d f : M) (n e2 e7 e61 e67 e151 : ℕ) :
    (a ^ e67 * (b ^ e2 * c ^ e7 * d ^ e61 * f ^ e151)) ^ n =
      (a ^ n) ^ e67 * ((b ^ n) ^ e2 * (c ^ n) ^ e7 * (d ^ n) ^ e61 * (f ^ n) ^ e151) := by
  ring

/-- The four local conditions leave exactly the classes `1, 2c, (2c)²` (exponents of
`7, 61, 67, 151`; the exponent of 2 is zero). -/
lemma classify : ∀ e2 e7 e61 e67 e151 : Fin 3, e2.val = 0 →
    ((67 : ZMod 19) ^ e67.val * (2 ^ e2.val * 7 ^ e7.val * 61 ^ e61.val * 151 ^ e151.val)) ^ 6
      = 1 →
    (1722 : ZMod 2017) ^ e67.val * (294 ^ e7.val * 294 ^ e151.val) = 1 →
    ((e67.val = 0 ∧ ((2 : ZMod 67) ^ e2.val * 7 ^ e7.val * 61 ^ e61.val * 151 ^ e151.val) ^ 22
        = 1) ∨
     (e67.val = 1 ∧
        (11 * ((2 : ZMod 67) ^ e2.val * 7 ^ e7.val * 61 ^ e61.val * 151 ^ e151.val) ^ 2) ^ 22
          = 1) ∨
     (e67.val = 2 ∧
        (11 * ((2 : ZMod 67) ^ e2.val * 7 ^ e7.val * 61 ^ e61.val * 151 ^ e151.val)) ^ 22
          = 1)) →
    (e7.val = 0 ∧ e61.val = 0 ∧ e67.val = 0 ∧ e151.val = 0) ∨
    (e7.val = 2 ∧ e61.val = 2 ∧ e67.val = 1 ∧ e151.val = 2) ∨
    (e7.val = 1 ∧ e61.val = 1 ∧ e67.val = 2 ∧ e151.val = 1) := by
  decide

/-- The descent map `u = y + z(201x + c z²)` lies in `{1, 2c, (2c)²}` modulo cubes, with the
cube-free parts of `2c` and `(2c)²` written as `278537996443 = 7²·61²·67·151²` and
`289437253 = 7·61·67²·151`. -/
theorem int_class {x y z : ℤ} (hx : x ≠ 0) (hxz : IsCoprime x z)
    (hE : y ^ 2 = x ^ 3 + z ^ 2 * (201 * x + 1114151985772 * z ^ 2) ^ 2) :
    ∃ R : ℤ, y + z * (201 * x + 1114151985772 * z ^ 2) = R ^ 3 ∨
      (y + z * (201 * x + 1114151985772 * z ^ 2)) * 278537996443 ^ 2 = R ^ 3 ∨
      (y + z * (201 * x + 1114151985772 * z ^ 2)) * 289437253 ^ 2 = R ^ 3 := by
  obtain ⟨u, hu⟩ : ∃ u, u = y + z * (201 * x + 1114151985772 * z ^ 2) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = y - z * (201 * x + 1114151985772 * z ^ 2) := ⟨_, rfl⟩
  rw [← hu]
  have huu := prod_eq hE hu hu'
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hu0 : u ≠ 0 := fun h => hx3 (by rw [← huu, h, zero_mul])
  have hu'0 : u' ≠ 0 := fun h => hx3 (by rw [← huu, h, mul_zero])
  obtain ⟨e2, he2⟩ : ∃ e, e = padicValInt 2 u % 3 := ⟨_, rfl⟩
  obtain ⟨e7, he7⟩ : ∃ e, e = padicValInt 7 u % 3 := ⟨_, rfl⟩
  obtain ⟨e61, he61⟩ : ∃ e, e = padicValInt 61 u % 3 := ⟨_, rfl⟩
  obtain ⟨e67, he67⟩ : ∃ e, e = padicValInt 67 u % 3 := ⟨_, rfl⟩
  obtain ⟨e151, he151⟩ : ∃ e, e = padicValInt 151 u % 3 := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d' : ℤ, d' = ((2 : ℕ) : ℤ) ^ e2 * ((7 : ℕ) : ℤ) ^ e7 *
      ((61 : ℕ) : ℤ) ^ e61 * ((151 : ℕ) : ℤ) ^ e151 := ⟨_, rfl⟩
  have hd0 : ((67 : ℕ) : ℤ) ^ e67 * d' ≠ 0 := by rw [hd']; positivity
  -- `u d²` is a cube
  obtain ⟨R, hR⟩ : ∃ R : ℤ, u * (((67 : ℕ) : ℤ) ^ e67 * d') ^ 2 = R ^ 3 := by
    apply int_cube (mul_ne_zero hu0 (pow_ne_zero 2 hd0))
    intro q hq
    have := Fact.mk hq
    rw [padicValInt.mul hu0 (pow_ne_zero 2 hd0), val_pow, hd', val_d q e2 e7 e61 e67 e151]
    by_cases hS : q = 2 ∨ q = 7 ∨ q = 61 ∨ q = 67 ∨ q = 151
    · rcases hS with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · have h3 := val_support hxz hE hu hu' hu0 hu'0 hS
      simp only [not_or] at hS
      simp [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, h3]
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hu0 (pow_ne_zero 2 hd0) (by rw [hR]; ring)
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (((67 : ℕ) : ℤ) ^ e67 * d') * u' = s ^ 3 :=
    int_cube_of_mul hR0 (T := ((67 : ℕ) : ℤ) ^ e67 * d' * x) (by
      rw [← hR]; linear_combination (((67 : ℕ) : ℤ) ^ e67 * d') ^ 3 * huu)
  -- the four local conditions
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
  have hnodal19 := local_nodal 19 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) hxz hE hu hu' (u := u) (u' := u')
  have hnodal2017 := local_nodal 2017 (by decide) (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) hxz hE hu hu' (u := u) (u' := u')
  have hd19 : ¬ ((19 : ℕ) : ℤ) ∣ ((67 : ℕ) : ℤ) ^ e67 * d' := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hd']
    push_cast
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))) (pow_ne_zero _ (by decide)))
      (pow_ne_zero _ (by decide)))
  have hd2017 : ¬ ((2017 : ℕ) : ℤ) ∣ ((67 : ℕ) : ℤ) ^ e67 * d' := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hd']
    push_cast
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))) (pow_ne_zero _ (by decide)))
      (pow_ne_zero _ (by decide)))
  have c19 := cube_char 19 6 (by norm_num) hd19 hR hs hnodal19.1 hnodal19.2
  have c2017 := cube_char 2017 672 (by norm_num) hd2017 hR hs hnodal2017.1 hnodal2017.2
  have hd67 : ¬ (67 : ℤ) ∣ d' := by
    rw [← (by norm_num : ((67 : ℕ) : ℤ) = 67), ← ZMod.intCast_zmod_eq_zero_iff_dvd, hd']
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))) (pow_ne_zero _ (by decide)))
      (pow_ne_zero _ (by decide))
  have hR' : u * (67 ^ (padicValInt 67 u % 3) * d') ^ 2 = R ^ 3 := by
    rw [← he67]; exact_mod_cast hR
  have hs' : (67 ^ (padicValInt 67 u % 3) * d') * u' = s ^ 3 := by
    rw [← he67]; exact_mod_cast hs
  have c67 := cube_char_67 hu0 hu'0 huu hd67 hR' hs' (local_67 hxz hE hu hu')
  rw [← he67] at c67
  -- reduce to the decidable table
  push_cast at c19 c2017
  rw [hd'] at c19 c2017 c67
  push_cast at c19 c2017 c67
  have p2 : (2 : ZMod 2017) ^ 672 = 1 := by decide +kernel
  have p7 : (7 : ZMod 2017) ^ 672 = 294 := by decide +kernel
  have p61 : (61 : ZMod 2017) ^ 672 = 1 := by decide +kernel
  have p67 : (67 : ZMod 2017) ^ 672 = 1722 := by decide +kernel
  have p151 : (151 : ZMod 2017) ^ 672 = 294 := by decide +kernel
  rw [pow_split, p2, p7, p61, p67, p151, one_pow, one_pow, one_mul, mul_one] at c2017
  have hlt : ∀ n : ℕ, n % 3 < 3 := fun n => Nat.mod_lt _ (by norm_num)
  have cls := classify ⟨e2, he2 ▸ hlt _⟩ ⟨e7, he7 ▸ hlt _⟩ ⟨e61, he61 ▸ hlt _⟩
    ⟨e67, he67 ▸ hlt _⟩ ⟨e151, he151 ▸ hlt _⟩ c2 c19 c2017 c67
  simp only at cls
  refine ⟨R, ?_⟩
  rcases cls with ⟨h7, h61, h67, h151⟩ | ⟨h7, h61, h67, h151⟩ | ⟨h7, h61, h67, h151⟩
  · left
    rw [← hR, hd', c2, h7, h61, h67, h151]
    norm_num
  · right; left
    rw [← hR, hd', c2, h7, h61, h67, h151]
    norm_num
  · right; right
    rw [← hR, hd', c2, h7, h61, h67, h151]
    norm_num

/-! ## Main results -/

/-- Assuming `HesseOnlyPoint`, every rational point of
`Y² = X³ + (201X + 1114151985772)²` has `X = 0`. -/
theorem x_eq_zero_of_hesse (hH : HesseOnlyPoint) (X Y : ℚ)
    (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) : X = 0 := by
  by_contra hX
  obtain ⟨x, y, z, hz, hxz, hXx, hYy⟩ := integral_model h
  have hz0 : z ≠ 0 := hz.ne'
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz0
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hX
    rw [hXx]
    simp
  have hE := int_eq hzq hXx hYy h
  have hU : Y + 201 * X + 1114151985772 =
      ((y + z * (201 * x + 1114151985772 * z ^ 2) : ℤ) : ℚ) / (z : ℚ) ^ 3 := by
    rw [hXx, hYy, eq_div_iff (pow_ne_zero 3 hzq)]
    push_cast
    field_simp
    ring
  obtain ⟨R, hR | hR | hR⟩ := int_class hx0 hxz hE
  · apply case_cube hH h hX (r := (R : ℚ) / z)
    have hRq : ((y + z * (201 * x + 1114151985772 * z ^ 2) : ℤ) : ℚ) = (R : ℚ) ^ 3 := by
      exact_mod_cast hR
    rw [hU, hRq, div_pow]
  · apply case_D hH h hX (r := (R : ℚ) / (2 * 278537996443 * z))
    have hRq : ((y + z * (201 * x + 1114151985772 * z ^ 2) : ℤ) : ℚ) * 278537996443 ^ 2 =
        (R : ℚ) ^ 3 := by exact_mod_cast hR
    rw [hU, div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero 3 hzq)
      (pow_ne_zero 3 (mul_ne_zero (by norm_num) hzq))]
    linear_combination (8 * 278537996443 * (z : ℚ) ^ 3) * hRq
  · apply case_D2 hH h hX (r := (R : ℚ) / (4 * 67 * 278537996443 * z))
    have hRq : ((y + z * (201 * x + 1114151985772 * z ^ 2) : ℤ) : ℚ) * 289437253 ^ 2 =
        (R : ℚ) ^ 3 := by exact_mod_cast hR
    rw [hU, div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero 3 hzq)
      (pow_ne_zero 3 (mul_ne_zero (by norm_num) hzq))]
    linear_combination (64 * 278537996443 ^ 2 * (z : ℚ) ^ 3) * hRq

/-- No rational point with `X > 0`, assuming `HesseOnlyPoint`. -/
theorem not_pos_of_hesse (hH : HesseOnlyPoint) (X Y : ℚ)
    (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) : ¬ 0 < X := fun hX =>
  hX.ne' (x_eq_zero_of_hesse hH X Y h)

/-- The affine rational points are exactly `(0, ±c)`, assuming `HesseOnlyPoint`. -/
theorem points_of_hesse (hH : HesseOnlyPoint) (X Y : ℚ)
    (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) :
    X = 0 ∧ (Y = 1114151985772 ∨ Y = -1114151985772) := by
  have hX := x_eq_zero_of_hesse hH X Y h
  refine ⟨hX, ?_⟩
  rw [hX] at h
  have : (Y - 1114151985772) * (Y + 1114151985772) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

end OMA.SemiMagicCubes.RectangleQuotientRank

#print axioms OMA.SemiMagicCubes.RectangleQuotientRank.x_eq_zero_of_hesse
#print axioms OMA.SemiMagicCubes.RectangleQuotientRank.not_pos_of_hesse
#print axioms OMA.SemiMagicCubes.RectangleQuotientRank.points_of_hesse
