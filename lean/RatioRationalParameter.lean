import RatioTwoSplit

/-!
# Rational parameters `k = a/b` in the ratio family `3/k³`

The ratio `3/k³ = 3b³/a³` with `k = a/b` in lowest terms and `3 ∤ ab`.
`(X, Y) ↦ (b⁶X/a², b⁹Y/a³)` identifies `E(3, k³)` with `Wab (3n) B`, where `n = a²` and
`B = 36b⁶`.
* The 3-adic termination of `RatioDescentFamily` applies.
* The descent constant is `κ = 8(9b⁶ − a⁶)`.

The primes of `b` are new. They are primes of multiplicative reduction, and
`delta_val_crit` fails there, so `(S1)` acquires a class `p^j` for each `p ∣ b`.

**Blocked direction (inert case, `b = 2`).** If `9·2⁶ − a⁶` has no prime `≡ 1 (mod 3)`, the class
of 2 survives. PARI gives rank 1 for `a = 1, 5, 17, 29, 107, 109`.
* `positivePoint_3_eighth`: `E(3, 1/8)` has the positive point `(4, 10)`, so the
  `E(24, 1)` orientation of ratio 24 cannot be excluded (`positivePoint_24_1`).
* `not_S1_control`: on the rescaled model `(n, B) = (1, 2304)`, the point `(256, 5120)` has
  `δ = 2¹¹`, so `(S1)` fails.
* `grid_24_of`: the remaining implication. If the other orientation `E(1, 24)` has no positive
  point, ratio 24 is excluded. PARI gives rank 0 for `E(1, 24)`, but that curve is outside the
  3-adic family, so the descent here does not reach it.

**One split prime kills both new classes (`b = 2^β`).**
* `(S1)`, `S1_twoPow`. Let `q ∣ 9b⁶ − a⁶` be a prime with 2 not a cube mod `q`. A point with
  `δ = 2^j 3^i U³` lifts to a primitive point of `d²v³ − du³ − 6nd·uvw = 2Bw³` with
  `d = 2^j 3^i` (`twisted_point`).
  * Modulo `q` this is the norm form of `𝔽_q(∛d)` (`B ≡ 4n³`).
  * Its zeros are trivial unless `d` is a cube (`cube_of_norm_zero`).
  * 3 is a cube mod `q`, so `j = 0`.
* `(S2)`, `S2_twoPow`. `class_split` gives the class of `π_q`. Two local conditions apply:
  * `local9'`, the 3-adic condition of `RatioSplitFamily.local9` for any `B = 9B₀`, `3 ∤ B₀`;
  * `local2`, a new 2-adic condition: `L₁ = 2^e u` with `u ≡ 1 (mod 2)`.
  * The finite test `TestTwo π` combines them. Alone, the 3-adic test always fails here, because
    3 is a cube mod `q`.
* `family_twoPow`: `¬ PositivePoint 3 ((a/2^β)³)` under these explicit hypotheses.

**New exclusions.** In every sorted rational cube grid, with minimal four-offset obstructions:

| `k` | ratio | four offsets |
|---|---|---|
| `7/2` | `24/343` | `0, 24, 343, 367` |
| `23/2` | `24/12167` | `0, 24, 12167, 12191` |
| `1/4` | `192` | `0, 1, 192, 193` |

For `23/2`, PARI's 2-descent leaves rank `[0, 2]`.

Survey (PARI evidence only): [RatioRationalParameter_survey.py](RatioRationalParameter_survey.py),
output in [RatioRationalParameter_survey.log](RatioRationalParameter_survey.log).
-/

namespace OMA.SemiMagicCubes.RatioRationalParameter

open RectangleQuotientRankDual RatioDescentFamily RatioSplitFamily RatioSplitCensus
open RatioThreeTripling (N_unit)

local notation "N" => padicNorm 3

/-! ## Scaling and the blocked control -/

/-- Positive points are invariant under a common positive scaling of `m` and `n`. -/
theorem positivePoint_scale {m n l : ℚ} (hl : 0 < l) (h : RectangleQuotient.PositivePoint m n) :
    RectangleQuotient.PositivePoint (l * m) (l * n) := by
  obtain ⟨X, Y, hX, hXY⟩ := h
  exact ⟨l ^ 2 * X, l ^ 3 * Y, by positivity, by linear_combination l ^ 6 * hXY⟩

/-- **Control.** `E(3, (1/2)³)` has the positive point `(4, 10)`. -/
theorem positivePoint_3_eighth : RectangleQuotient.PositivePoint 3 (1 / 8) :=
  ⟨4, 10, by norm_num, by norm_num⟩

/-- The `E(24, 1)` orientation of ratio 24 has a positive point. -/
theorem positivePoint_24_1 : RectangleQuotient.PositivePoint 24 1 := by
  have h := positivePoint_scale (l := 8) (by norm_num) positivePoint_3_eighth
  norm_num at h
  exact h

lemma v2_two : padicValRat 2 (2 : ℚ) = 1 := by
  have h := padicValRat.self (p := 2) (by norm_num)
  simpa using h

lemma v2_4608 : padicValRat 2 4608 = 9 := by
  rw [show (4608 : ℚ) = 2 ^ 9 * 9 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.pow, v2_two]
  have h9 : padicValRat 2 (9 : ℚ) = 0 := by
    rw [show (9 : ℚ) = ((9 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rfl
  rw [h9]; norm_num

/-- **`(S1)` fails for `k = 1/2`.** On `(n, B) = (1, 2304)` the point `(256, 5120)` has
`δ = 2¹¹`, which is not in `{1, 2B, (2B)²}·ℚ*³` because `v₂(2B) = 9`. -/
theorem not_S1_control : ¬ S1 1 2304 := by
  intro h
  obtain ⟨i, -, U, hU⟩ := h 256 5120 (by norm_num [f]) (by norm_num)
  have hδ : (5120 : ℚ) - 3 * ((1 : ℤ) : ℚ) * 256 - ((2304 : ℤ) : ℚ) = 2 ^ 11 := by norm_num
  rw [hδ, show 2 * ((2304 : ℤ) : ℚ) = 4608 by norm_num] at hU
  have hU0 : U ≠ 0 := by rintro rfl; norm_num at hU
  have hv := congrArg (padicValRat 2) hU
  rw [padicValRat.pow, v2_two,
    padicValRat.mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero 3 hU0), padicValRat.pow,
    padicValRat.pow, v2_4608] at hv
  push_cast at hv
  omega

/-- **The remaining implication for ratio 24.** It suffices that `E(1, 24)` has no positive
point. -/
theorem grid_24_of (h : ¬ RectangleQuotient.PositivePoint 1 24) {x : ResearchClaims.Grid ℚ}
    (hx : ResearchClaims.SortedRootGrid x) {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 1 / 24 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 24 / 1 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) h hx hik hjl

/-! ## The norm form of `K(∛d)` -/

/-- A nontrivial zero of `a³ + d b³ + d² c³ − 3d·abc` forces `d` to be a cube. For `c = 1`,
`(d − ab)³ − d(b² − a)³ = −(b³ − d)·N(a, b, 1)` gives the explicit cube root. -/
theorem cube_of_norm_zero {K : Type*} [Field K] {d a b c : K}
    (h : a ^ 3 + d * b ^ 3 + d ^ 2 * c ^ 3 - 3 * d * a * b * c = 0) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ ∃ r : K, r ^ 3 = d := by
  by_cases hc : c = 0
  · subst hc
    by_cases hb : b = 0
    · subst hb
      left
      refine ⟨?_, rfl, rfl⟩
      have : a ^ 3 = 0 := by linear_combination h
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    · right
      refine ⟨-a / b, ?_⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 3 hb)]
      linear_combination -h
  · right
    obtain ⟨a', rfl⟩ : ∃ a', a = a' * c := ⟨a / c, by field_simp⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' * c := ⟨b / c, by field_simp⟩
    have hN : a' ^ 3 + d * b' ^ 3 + d ^ 2 - 3 * d * a' * b' = 0 := by
      have h' : c ^ 3 * (a' ^ 3 + d * b' ^ 3 + d ^ 2 - 3 * d * a' * b') = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp h' with h0 | h0
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h0) hc
      · exact h0
    by_cases hab : b' ^ 2 = a'
    · subst hab
      refine ⟨b', ?_⟩
      have h2 : (b' ^ 3 - d) ^ 2 = 0 := by linear_combination hN
      have h3 : b' ^ 3 - d = 0 := (pow_eq_zero_iff (by norm_num)).mp h2
      linear_combination h3
    · have hne : b' ^ 2 - a' ≠ 0 := sub_ne_zero.mpr hab
      refine ⟨(d - a' * b') / (b' ^ 2 - a'), ?_⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 3 hne)]
      linear_combination (-(b' ^ 3 - d)) * hN

/-! ## `(S1)` at the primes of `b = 2^β` -/

/-- A point with `δ = d·U³` lifts to a primitive integral point of the twisted cover
`d²v³ − du³ − 6nd·uvw = 2Bw³`. -/
theorem twisted_point {n B d : ℤ} (hd : d ≠ 0) {x y U : ℚ} (heq : y ^ 2 = f (3 * n) B x)
    (hx : x ≠ 0) (hU : y - 3 * n * x - B = d * U ^ 3) :
    ∃ u v w : ℤ, Primitive u v w ∧
      d ^ 2 * v ^ 3 - d * u ^ 3 - 6 * n * d * u * v * w = 2 * B * w ^ 3 := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hAB : (y - 3 * n * x - B) * (y + 3 * n * x + B) = x ^ 3 := by
    simp only [f] at heq; linear_combination heq
  have hU0 : U ≠ 0 := by
    rintro rfl
    rw [hU] at hAB
    exact pow_ne_zero 3 hx (by rw [← hAB]; ring)
  set V := x / (d * U) with hVdef
  have hVU : d * U * V = x := by rw [hVdef]; field_simp
  have hV3 : (d : ℚ) ^ 2 * V ^ 3 = y + 3 * n * x + B := by
    have e : (d : ℚ) ^ 2 * V ^ 3 * (d * U ^ 3) = (y + 3 * n * x + B) * (d * U ^ 3) := by
      calc (d : ℚ) ^ 2 * V ^ 3 * (d * U ^ 3) = (d * U * V) ^ 3 := by ring
        _ = x ^ 3 := by rw [hVU]
        _ = (y + 3 * n * x + B) * (d * U ^ 3) := by rw [← hU, ← hAB]; ring
    exact mul_right_cancel₀ (mul_ne_zero hdq (pow_ne_zero 3 hU0)) e
  have hcurve : (d : ℚ) ^ 2 * V ^ 3 - d * U ^ 3 - 6 * n * d * U * V = 2 * B := by
    have e : 6 * (n : ℚ) * d * U * V = 6 * n * (d * U * V) := by ring
    rw [hV3, ← hU, e, hVU]; ring
  obtain ⟨u₁, hu₁def⟩ : ∃ u₁ : ℤ, u₁ = U.num * V.den := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁def⟩ : ∃ v₁ : ℤ, v₁ = V.num * U.den := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁def⟩ : ∃ w₁ : ℤ, w₁ = (U.den : ℤ) * V.den := ⟨_, rfl⟩
  have hw₁ : w₁ ≠ 0 := by
    rw [hw₁def]; exact mul_ne_zero (by exact_mod_cast U.den_nz) (by exact_mod_cast V.den_nz)
  have hu₁ : (u₁ : ℚ) = U * w₁ := by
    rw [hu₁def, hw₁def]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hv₁ : (v₁ : ℚ) = V * w₁ := by
    rw [hv₁def, hw₁def]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hH₁ : d ^ 2 * v₁ ^ 3 - d * u₁ ^ 3 - 6 * n * d * u₁ * v₁ * w₁ = 2 * B * w₁ ^ 3 := by
    have e : (d : ℚ) ^ 2 * v₁ ^ 3 - d * u₁ ^ 3 - 6 * n * d * u₁ * v₁ * w₁ = 2 * B * w₁ ^ 3 := by
      rw [hu₁, hv₁]; linear_combination (w₁ : ℚ) ^ 3 * hcurve
    exact_mod_cast e
  obtain ⟨g, u, v, w, hg, rfl, rfl, rfl, hprim⟩ :=
    RatioThreeDescent.exists_primitive u₁ v₁ w₁ hw₁
  refine ⟨u, v, w, hprim, ?_⟩
  have e : g ^ 3 * (d ^ 2 * v ^ 3 - d * u ^ 3 - 6 * n * d * u * v * w) =
      g ^ 3 * (2 * B * w ^ 3) := by linear_combination hH₁
  exact mul_left_cancel₀ (pow_ne_zero 3 hg.ne') e

/-- Euler's criterion, the easy half, for an integer `c`. -/
lemma not_cube_of_euler {q : ℕ} (hq : q.Prime) (h3 : q % 3 = 1) {c : ℕ} (hc : ¬ q ∣ c)
    (h : c ^ ((q - 1) / 3) % q ≠ 1) : ¬ ∃ r : ZMod q, r ^ 3 = c := by
  have := Fact.mk hq
  have h2 := hq.two_le
  rintro ⟨r, hr⟩
  have hc0 : (c : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hc
  have hr0 : r ≠ 0 := by rintro rfl; apply hc0; rw [← hr]; ring
  have hf : r ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
  have e : ((c ^ ((q - 1) / 3) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    push_cast
    rw [← hr, ← pow_mul, Nat.mul_div_cancel' (by omega : 3 ∣ q - 1), hf]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < q)] at e
  exact h e

lemma vp_twelve_two_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (β : ℕ) :
    padicValRat p (12 * 2 ^ (6 * β) : ℚ) = 0 := by
  rw [show (12 * 2 ^ (6 * β) : ℚ) = ((12 * 2 ^ (6 * β) : ℕ) : ℚ) by push_cast; ring,
    padicValRat.of_nat]
  have hnd : ¬ p ∣ 12 * 2 ^ (6 * β) := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h | h
    · rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num] at h
      rcases (Nat.Prime.dvd_mul hp.out).mp h with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
          (hp.out.dvd_of_dvd_pow h))
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h)
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h))
  rw [padicValNat.eq_zero_of_not_dvd hnd]; rfl

lemma vp_two_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : padicValRat p (2 : ℚ) = 0 := by
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
  have hnd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  rw [padicValNat.eq_zero_of_not_dvd hnd]; rfl

/-- **`(S1)` for `n = a²`, `B = 36·2^{6β}`.** Every prime `p ≠ 2, 3` passes `delta_val_crit`.
At 2, the class `2^j` is excluded by a prime `q ∣ 9·2^{6β} − a⁶` modulo which 2 is not a cube. -/
theorem S1_twoPow (a : ℤ) (β : ℕ) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hqa : ¬ (q : ℤ) ∣ a) (hqd : (q : ℤ) ∣ 9 * (2 ^ β) ^ 6 - a ^ 6)
    (h2 : ¬ ∃ r : ZMod q, r ^ 3 = 2) : S1 (a ^ 2) (36 * (2 ^ β) ^ 6) := by
  intro x y heq hx
  have ha0 : a ≠ 0 := by rintro rfl; exact hqa (dvd_zero _)
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  have hn : ((a ^ 2 : ℤ) : ℚ) ≠ 0 := by push_cast; exact pow_ne_zero 2 haq
  have hB : ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ) ≠ 0 := by push_cast; positivity
  have hAB : (y - 3 * ((a ^ 2 : ℤ) : ℚ) * x - ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ)) *
      (y + 3 * ((a ^ 2 : ℤ) : ℚ) * x + ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ)) = x ^ 3 := by
    simp only [f] at heq; linear_combination heq
  have hA : y - 3 * ((a ^ 2 : ℤ) : ℚ) * x - ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ) ≠ 0 := by
    intro h; exact pow_ne_zero 3 hx (by rw [← hAB, h, zero_mul])
  set δ := y - 3 * ((a ^ 2 : ℤ) : ℚ) * x - ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ) with hδdef
  -- valuations away from 2 and 3
  have hval : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → (3 : ℤ) ∣ padicValRat p δ := by
    intro p hp hp2 hp3
    have := Fact.mk hp
    have hr : ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ) / (3 * ((a ^ 2 : ℤ) : ℚ)) =
        (12 * 2 ^ (6 * β) : ℚ) / (a : ℚ) ^ 2 := by
      push_cast; field_simp; ring
    have h6 : (6 : ℚ) * ((a ^ 2 : ℤ) : ℚ) = 6 * (a : ℚ) ^ 2 := by push_cast; ring
    have hva : 0 ≤ padicValRat p (a : ℚ) := by
      rw [padicValRat.of_int]; exact_mod_cast Nat.zero_le _
    have vA : padicValRat p ((12 * 2 ^ (6 * β) : ℚ) / (a : ℚ) ^ 2) =
        -(2 * padicValRat p (a : ℚ)) := by
      rw [padicValRat.div (by positivity) (pow_ne_zero 2 haq), vp_twelve_two_pow hp2 hp3,
        padicValRat.pow]
      push_cast; ring
    have vB : padicValRat p (6 * (a : ℚ) ^ 2) = 2 * padicValRat p (a : ℚ) := by
      rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 haq), padicValRat.pow,
        (RatioThreeDescent.vp_small hp2 hp3).1]
      push_cast; ring
    refine delta_val_crit hn hB heq hx ?_ ?_ <;> rw [hr, h6, vA, vB] <;> omega
  -- the 2-adic exponent
  obtain ⟨j, hj3, hjv⟩ : ∃ j : ℕ, j < 3 ∧ (3 : ℤ) ∣ padicValRat 2 δ - j := by
    have : padicValRat 2 δ % 3 = 0 ∨ padicValRat 2 δ % 3 = 1 ∨ padicValRat 2 δ % 3 = 2 := by
      omega
    rcases this with h | h | h
    · exact ⟨0, by norm_num, by omega⟩
    · exact ⟨1, by norm_num, by omega⟩
    · exact ⟨2, by norm_num, by omega⟩
  have hδ₂ : δ / 2 ^ j ≠ 0 := div_ne_zero hA (by positivity)
  obtain ⟨i, U, hi, hU⟩ := RatioThreeDescent.rat_cube hδ₂ fun p hp hp3 => by
    have := Fact.mk hp
    rw [padicValRat.div hA (by positivity), padicValRat.pow]
    by_cases hp2 : p = 2
    · subst hp2
      rw [v2_two]
      simpa using hjv
    · rw [vp_two_eq_zero hp2]
      simpa using hval p hp hp2 hp3
  have hδU : δ = ((2 ^ j * 3 ^ i : ℤ) : ℚ) * U ^ 3 := by
    rw [div_eq_iff (by positivity)] at hU
    rw [hU]; push_cast; ring
  -- the twisted cover modulo `q`
  obtain ⟨u, v, w, hprim, hH⟩ := twisted_point (n := a ^ 2) (B := 36 * (2 ^ β) ^ 6)
    (d := 2 ^ j * 3 ^ i) (by positivity) heq hx (by rw [← hδdef]; exact hδU)
  have := Fact.mk hq
  have hq9 : ((9 * (2 ^ β) ^ 6 - a ^ 6 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqd
  push_cast at hq9
  have hHq := congrArg (Int.cast : ℤ → ZMod q) hH
  push_cast at hHq
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h0')
  have h3q : (3 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h0')
  have haq' : (a : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqa
  have hnorm : (-(2 * (a : ZMod q) ^ 2 * w)) ^ 3 + ((2 : ZMod q) ^ j * 3 ^ i) * (-(u : ZMod q)) ^ 3 +
      ((2 : ZMod q) ^ j * 3 ^ i) ^ 2 * (v : ZMod q) ^ 3 -
      3 * ((2 : ZMod q) ^ j * 3 ^ i) * (-(2 * (a : ZMod q) ^ 2 * w)) * (-(u : ZMod q)) *
        (v : ZMod q) = 0 := by
    linear_combination hHq + 8 * (w : ZMod q) ^ 3 * hq9
  rcases cube_of_norm_zero hnorm with ⟨hw0, hu0, hv0⟩ | ⟨r, hr⟩
  · exfalso
    have hw0' : (w : ZMod q) = 0 := by
      have : 2 * (a : ZMod q) ^ 2 * w = 0 := neg_eq_zero.mp hw0
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_ne_zero h2q (pow_ne_zero 2 haq'))
      · exact h
    apply hprim q hq
    refine ⟨?_, ?_, ?_⟩
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (neg_eq_zero.mp hu0)
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hv0
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hw0'
  -- `3` is a cube modulo `q`, hence so is `2^j`, hence `j = 0`
  have hb : ((2 : ZMod q) ^ β) ≠ 0 := pow_ne_zero _ h2q
  have hw0 : ((a : ZMod q) ^ 2 / ((2 : ZMod q) ^ β) ^ 2) ^ 3 = 9 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 3 (pow_ne_zero 2 hb))]
    linear_combination -hq9
  have hc3' : (((a : ZMod q) ^ 2 / ((2 : ZMod q) ^ β) ^ 2) ^ 2 / 3) ^ 3 = 3 := by
    rw [div_pow, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hw0,
      div_eq_iff (pow_ne_zero 3 h3q)]
    norm_num
  obtain ⟨c3, hc3⟩ : ∃ c3 : ZMod q, c3 ^ 3 = 3 := ⟨_, hc3'⟩
  have hc30 : c3 ≠ 0 := by
    rintro rfl; apply h3q; rw [← hc3]; ring
  have hcube : (r / c3 ^ i) ^ 3 = (2 : ZMod q) ^ j := by
    rw [div_pow, ← pow_mul, mul_comm i 3, pow_mul, hc3, hr,
      mul_div_assoc, div_self (pow_ne_zero i h3q), mul_one]
  have hj0 : j = 0 := by
    interval_cases j
    · rfl
    · exact absurd ⟨r / c3 ^ i, by rw [hcube]; ring⟩ h2
    · refine absurd ⟨(r / c3 ^ i) ^ 2 / 2, ?_⟩ h2
      rw [div_pow, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hcube,
        div_eq_iff (pow_ne_zero 3 h2q)]
      ring
  subst hj0
  have h2b : (2 * ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ)) = 9 * (2 * (2 : ℚ) ^ (2 * β)) ^ 3 := by
    push_cast; ring
  have hδU' : δ = 3 ^ i * U ^ 3 := by rw [hδU]; push_cast; ring
  have hM : (2 * (2 : ℚ) ^ (2 * β)) ≠ 0 := by positivity
  interval_cases i
  · exact ⟨0, by norm_num, U, by rw [hδU']; ring⟩
  · refine ⟨2, by norm_num, U / (3 * (2 * (2 : ℚ) ^ (2 * β)) ^ 2), ?_⟩
    rw [hδU', h2b, div_pow]
    field_simp
    ring
  · refine ⟨1, by norm_num, U / (2 * (2 : ℚ) ^ (2 * β)), ?_⟩
    rw [hδU', h2b, div_pow]
    field_simp
    ring

/-! ## `(S2)`: the 3-adic and 2-adic conditions -/

open RatioThreeDescent (three_dvd_of_sq cast_ne_zero_of_not_dvd) in
/-- **`local9` for any `B = 9B₀`, `3 ∤ B₀`.** On a primitive point of
`H : t³ − v³ − 6ntvw = 2Bw³` with `3 ∤ n`, a factorization `L₁ = s·e·(√−3)^j·γ³` puts
`Q = e·γ³` in one of the two residue alternatives of `RatioSplitFamily.local9`. -/
theorem local9' {n B₀ t v w s : ℤ} {e γ : ℤ × ℤ} {j : Fin 2} (hn3 : ¬ (3 : ℤ) ∣ n)
    (hB₀ : ¬ (3 : ℤ) ∣ B₀) (hprim : Primitive t v w) (hH : OnH n (9 * B₀) t v w)
    (hdec : L1 n t v w = zsmul s (zmul (zmul e (sqrt3pow j)) (zcube γ))) :
    (3 * ((s * (zmul e (zcube γ)).1 : ℤ) : ZMod 9) ≠ 0 ∧
      3 * (((s * (zmul e (zcube γ)).2 : ℤ) : ZMod 9) -
        2 * ((s * (zmul e (zcube γ)).1 : ℤ) : ZMod 9)) = 0) ∨
    (3 * ((s * (zmul e (zcube γ)).1 : ℤ) : ZMod 9) ≠ 0 ∧
      ((s * (zmul e (zcube γ)).2 : ℤ) : ZMod 9) = 0) := by
  unfold OnH at hH
  have hp3 : ¬ ((3 : ℤ) ∣ t ∧ (3 : ℤ) ∣ v ∧ (3 : ℤ) ∣ w) := by
    exact_mod_cast hprim 3 Nat.prime_three
  obtain ⟨m, hm⟩ : (3 : ℤ) ∣ t - v := by
    have hc := congrArg (Int.cast : ℤ → ZMod 3) hH
    push_cast at hc
    have : ((t - v : ℤ) : ZMod 3) = 0 := by
      push_cast
      revert hc
      generalize (t : ZMod 3) = T; generalize (v : ZMod 3) = V; generalize (w : ZMod 3) = W
      generalize (n : ZMod 3) = Nn; generalize (B₀ : ZMod 3) = Bz
      revert T V W Nn Bz; decide
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
  have ht : t = v + 3 * m := by linarith
  have hw3 : (3 : ℤ) ∣ w := by
    by_contra hw3
    have hv3 : (3 : ℤ) ∣ v := by
      have e3 : 3 * (2 * n * v ^ 2 * w) =
          3 * (3 * (m * v ^ 2 + 3 * m ^ 2 * v + 3 * m ^ 3 - 2 * n * m * v * w -
            2 * B₀ * w ^ 3)) := by
        rw [ht] at hH; linear_combination -hH
      have e := mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) e3
      have hd : (3 : ℤ) ∣ 2 * n * v ^ 2 * w := ⟨_, e⟩
      rcases Int.prime_three.dvd_or_dvd hd with h | h
      · rcases Int.prime_three.dvd_or_dvd h with h | h
        · rcases Int.prime_three.dvd_or_dvd h with h | h
          · exact absurd h (by decide)
          · exact absurd h hn3
        · exact three_dvd_of_sq h
      · exact absurd h hw3
    obtain ⟨v₁, hv₁⟩ := hv3
    obtain ⟨t₁, ht₁⟩ : (3 : ℤ) ∣ t := by rw [ht, hv₁]; exact ⟨v₁ + m, by ring⟩
    have e27 : 9 * (3 * (t₁ ^ 3 - v₁ ^ 3 - 2 * n * t₁ * v₁ * w)) = 9 * (2 * B₀ * w ^ 3) := by
      rw [ht₁, hv₁] at hH; linear_combination hH
    have e := mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) e27
    have hd : (3 : ℤ) ∣ 2 * B₀ * w ^ 3 := ⟨_, e.symm⟩
    rcases Int.prime_three.dvd_or_dvd hd with h | h
    · rcases Int.prime_three.dvd_or_dvd h with h | h
      · exact absurd h (by decide)
      · exact hB₀ h
    · exact hw3 (Int.prime_three.dvd_of_dvd_pow h)
  obtain ⟨w', hw'⟩ := hw3
  have hv3 : ¬ (3 : ℤ) ∣ v := fun hv =>
    hp3 ⟨by rw [ht]; exact dvd_add hv (dvd_mul_right 3 m), hv, ⟨w', hw'⟩⟩
  obtain ⟨n', hn'⟩ : (3 : ℤ) ∣ m - 2 * n * w' := by
    have e9 : 9 * (v ^ 2 * (m - 2 * n * w') + 3 * (m ^ 2 * v + m ^ 3 - 2 * n * m * v * w' -
        2 * (9 * B₀) * w' ^ 3)) = 9 * 0 := by
      rw [ht, hw'] at hH; linear_combination hH
    have e := mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) e9
    have hd : (3 : ℤ) ∣ v ^ 2 * (m - 2 * n * w') :=
      ⟨-(m ^ 2 * v + m ^ 3 - 2 * n * m * v * w' - 2 * (9 * B₀) * w' ^ 3), by
        linear_combination e⟩
    rcases Int.prime_three.dvd_or_dvd hd with h | h
    · exact absurd (three_dvd_of_sq h) hv3
    · exact h
  obtain ⟨n'', hn''⟩ : (3 : ℤ) ∣ n' - n * w' := by
    have e27 : 27 * (v ^ 2 * n' + m ^ 2 * v + m ^ 3 - 2 * n * m * v * w' - 18 * B₀ * w' ^ 3) =
        27 * 0 := by
      rw [ht, hw'] at hH; linear_combination hH - 9 * v ^ 2 * hn'
    have e := mul_left_cancel₀ (by norm_num : (27 : ℤ) ≠ 0) e27
    have c1 := congrArg (Int.cast : ℤ → ZMod 3) e
    have c2 := congrArg (Int.cast : ℤ → ZMod 3) hn'
    push_cast at c1 c2
    have hvz := cast_ne_zero_of_not_dvd hv3
    have : ((n' - n * w' : ℤ) : ZMod 3) = 0 := by
      push_cast
      revert c1 c2 hvz
      generalize (v : ZMod 3) = V; generalize (w' : ZMod 3) = W; generalize (n : ZMod 3) = Nn
      generalize (n' : ZMod 3) = P; generalize (m : ZMod 3) = M; generalize (B₀ : ZMod 3) = Bz
      revert V W Nn P M Bz; decide
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
  rcases j with ⟨_ | _ | j, hj⟩
  · left
    rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, zmul_sqrt0] at hdec
    have h1 : v - 2 * n * w = s * (zmul e (zcube γ)).1 := congrArg Prod.fst hdec
    have h2 : t + v = s * (zmul e (zcube γ)).2 := congrArg Prod.snd hdec
    refine ⟨?_, ?_⟩
    · rw [← h1]
      apply three_mul_ne
      rintro ⟨c, hc⟩; apply hv3; exact ⟨c + 2 * n * w', by rw [hw'] at hc; linear_combination hc⟩
    · have : ((3 * (t + v - 2 * (v - 2 * n * w)) : ℤ) : ZMod 9) = 0 :=
        cast9_zero ⟨m + 4 * n * w', by rw [ht, hw']; ring⟩
      rw [← h1, ← h2]; push_cast at this ⊢; exact this
  · right
    rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, zmul_sqrt1] at hdec
    have h1 : v - 2 * n * w = s * ((zmul e (zcube γ)).1 - 2 * (zmul e (zcube γ)).2) :=
      congrArg Prod.fst hdec
    have h2 : t + v = s * (2 * (zmul e (zcube γ)).1 - (zmul e (zcube γ)).2) :=
      congrArg Prod.snd hdec
    have q1 : s * (zmul e (zcube γ)).1 = v + 6 * n * w' + 6 * n' := by
      have : 3 * (s * (zmul e (zcube γ)).1) = 3 * (v + 6 * n * w' + 6 * n') := by
        linear_combination h1 - 2 * h2 + 2 * ht + 2 * n * hw' + 6 * hn'
      exact mul_left_cancel₀ (by norm_num) this
    have q2 : s * (zmul e (zcube γ)).2 = 9 * (n * w' + n'') := by
      have : 3 * (s * (zmul e (zcube γ)).2) = 3 * (9 * (n * w' + n'')) := by
        linear_combination 2 * h1 - h2 + ht + 4 * n * hw' + 3 * hn' + 9 * hn''
      exact mul_left_cancel₀ (by norm_num) this
    refine ⟨?_, ?_⟩
    · rw [q1]; apply three_mul_ne
      rintro ⟨c, hc⟩; apply hv3; exact ⟨c - 2 * n * w' - 2 * n', by linear_combination hc⟩
    · rw [q2]; exact cast9_zero ⟨_, rfl⟩
  · omega

/-- Reduction modulo 2, into `𝔽₄ = ℤ[ζ]/2`. -/
def cast2 (p : ℤ × ℤ) : ZMod 2 × ZMod 2 := ((p.1 : ZMod 2), (p.2 : ZMod 2))

def pmul2 (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

lemma cast2_zmul (x y : ℤ × ℤ) : cast2 (zmul x y) = pmul2 (cast2 x) (cast2 y) := by
  simp only [cast2, zmul, pmul2, Int.cast_sub, Int.cast_mul, Int.cast_add]

lemma f4_domain : ∀ x y : ZMod 2 × ZMod 2, x ≠ (0, 0) → y ≠ (0, 0) → pmul2 x y ≠ (0, 0) := by
  decide

lemma f4_cube : ∀ x : ZMod 2 × ZMod 2, x ≠ (0, 0) → pmul2 x (pmul2 x x) = (1, 0) := by decide

lemma pmul2_one : ∀ x : ZMod 2 × ZMod 2, pmul2 x (1, 0) = x := by decide

lemma cast2_sqrt3 (j : Fin 2) : cast2 (sqrt3pow j) = (1, 0) := by
  fin_cases j <;> decide +kernel

lemma cast2_even {z : ℤ} : (z : ZMod 2) = 0 ↔ Even z := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]; norm_num

/-- **The 2-adic condition.** If `n` is odd and `2⁸ ∣ B`, every primitive point of `H` has
`L₁ ≡ 1 (mod 2)` or `L₁ = 2u` with `u ≡ 1 (mod 2)`. -/
theorem local2 {n B t v w : ℤ} (hn : Odd n) (hB : (2 : ℤ) ^ 8 ∣ B) (hprim : Primitive t v w)
    (hH : OnH n B t v w) :
    (Odd (v - 2 * n * w) ∧ Even (t + v)) ∨
      ∃ u₁ u₂ : ℤ, (v - 2 * n * w, t + v) = (2 * u₁, 2 * u₂) ∧ Odd u₁ ∧ Even u₂ := by
  unfold OnH at hH
  obtain ⟨B₁, rfl⟩ := hB
  have hp2 : ¬ ((2 : ℤ) ∣ t ∧ (2 : ℤ) ∣ v ∧ (2 : ℤ) ∣ w) := by
    exact_mod_cast hprim 2 Nat.prime_two
  have htv : (t : ZMod 2) = (v : ZMod 2) := by
    have hc := congrArg (Int.cast : ℤ → ZMod 2) hH
    push_cast at hc
    revert hc
    generalize (t : ZMod 2) = T; generalize (v : ZMod 2) = V; generalize (w : ZMod 2) = W
    generalize (n : ZMod 2) = Nn; generalize (B₁ : ZMod 2) = Bz
    revert T V W Nn Bz; decide
  have hnz : (n : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.mpr hn
  rcases Int.even_or_odd t with ht | ht
  · have hv : Even v := by rw [← cast2_even, ← htv, cast2_even]; exact ht
    have hwo : Odd w := by
      rw [← Int.not_even_iff_odd]
      intro hw
      exact hp2 ⟨even_iff_two_dvd.mp ht, even_iff_two_dvd.mp hv, even_iff_two_dvd.mp hw⟩
    have hw : (w : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.mpr hwo
    obtain ⟨t₁, rfl⟩ := ht
    obtain ⟨v₁, rfl⟩ := hv
    have hc : (t₁ : ZMod 2) = 0 ∧ (v₁ : ZMod 2) = 0 := by
      have e8 : 8 * (t₁ ^ 3 - v₁ ^ 3 - 3 * n * t₁ * v₁ * w) = 8 * (64 * B₁ * w ^ 3) := by
        linear_combination hH
      have e := mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) e8
      have c := congrArg (Int.cast : ℤ → ZMod 2) e
      push_cast at c
      rw [hnz, hw] at c
      revert c
      generalize (t₁ : ZMod 2) = T; generalize (v₁ : ZMod 2) = V; generalize (B₁ : ZMod 2) = Bz
      revert T V Bz; decide
    obtain ⟨t₂, ht₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t₁ 2).mp hc.1
    obtain ⟨v₂, hv₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v₁ 2).mp hc.2
    push_cast at ht₂ hv₂
    right
    refine ⟨2 * v₂ - n * w, 2 * (t₂ + v₂), ?_, ?_, ⟨t₂ + v₂, by ring⟩⟩
    · rw [ht₂, hv₂]; ext <;> ring
    · obtain ⟨k, hk⟩ := Int.odd_mul.mpr ⟨hn, hwo⟩
      exact ⟨v₂ - k - 1, by linarith⟩
  · have hv : Odd v := by
      rw [← ZMod.intCast_eq_one_iff_odd, ← htv, ZMod.intCast_eq_one_iff_odd]; exact ht
    left
    obtain ⟨a, ha⟩ := ht
    obtain ⟨b, hb⟩ := hv
    exact ⟨⟨b - n * w, by linarith⟩, ⟨a + b + 1, by linarith⟩⟩

/-- From `s·P` in the 2-adic shape of `local2` and `P ≢ 0 (mod 2)`: `P ≡ 1 (mod 2)`. -/
lemma unit_class_two {s : ℤ} {P : ℤ × ℤ} (hP : cast2 P ≠ (0, 0))
    (h : (Odd (s * P.1) ∧ Even (s * P.2)) ∨
      ∃ u₁ u₂ : ℤ, (s * P.1, s * P.2) = (2 * u₁, 2 * u₂) ∧ Odd u₁ ∧ Even u₂) :
    cast2 P = (1, 0) := by
  have key : Odd P.1 ∧ Even P.2 := by
    rcases Int.even_or_odd s with hs | hs
    · rcases h with ⟨h1, -⟩ | ⟨u₁, u₂, he, h1, h2⟩
      · exact absurd h1 (Int.not_odd_iff_even.mpr (Int.even_mul.mpr (Or.inl hs)))
      · obtain ⟨s', rfl⟩ := hs
        simp only [Prod.mk.injEq] at he
        have e1 : s' * P.1 = u₁ := by linarith [he.1]
        have e2 : s' * P.2 = u₂ := by linarith [he.2]
        rw [← e1] at h1
        rw [← e2] at h2
        have ho := Int.odd_mul.mp h1
        refine ⟨ho.2, ?_⟩
        rcases Int.even_mul.mp h2 with h | h
        · exact absurd h (Int.not_even_iff_odd.mpr ho.1)
        · exact h
    · rcases h with ⟨h1, h2⟩ | ⟨u₁, u₂, he, h1, h2⟩
      · refine ⟨(Int.odd_mul.mp h1).2, ?_⟩
        rcases Int.even_mul.mp h2 with h | h
        · exact absurd h (Int.not_even_iff_odd.mpr hs)
        · exact h
      · exfalso
        apply hP
        simp only [Prod.mk.injEq] at he
        have e1 : Even (s * P.1) := ⟨u₁, by linarith [he.1]⟩
        have e2 : Even (s * P.2) := ⟨u₂, by linarith [he.2]⟩
        have p1 : Even P.1 := (Int.even_mul.mp e1).resolve_left (Int.not_even_iff_odd.mpr hs)
        have p2 : Even P.2 := (Int.even_mul.mp e2).resolve_left (Int.not_even_iff_odd.mpr hs)
        simp only [cast2, Prod.mk.injEq]
        exact ⟨cast2_even.mpr p1, cast2_even.mpr p2⟩
  simp only [cast2, Prod.mk.injEq]
  exact ⟨ZMod.intCast_eq_one_iff_odd.mpr key.1, cast2_even.mpr key.2⟩

/-- **The combined local test.** As `Test9`, but a class may also be removed by the 2-adic
condition `ζ^i ρ ≡ 1 (mod 2)` of `local2`. -/
def TestTwo (x : ℤ × ℤ) : Prop :=
  ∀ (i : Fin 3) (a : Fin 5) (A B : ZMod 9),
    (3 * (pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube (A, B))).1 ≠ 0 →
      3 * ((pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube (A, B))).2 -
        2 * (pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube (A, B))).1) = 0 →
      cast2 (zmul (zpowζ i) (rep x a)) ≠ (1, 0)) ∧
    (3 * (pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube (A, B))).1 ≠ 0 →
      (pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube (A, B))).2 = 0 →
      (i = 0 ∧ a = 0) ∨ cast2 (zmul (zpowζ i) (rep x a)) ≠ (1, 0))

lemma znorm_odd {x : ℤ × ℤ} (hq : (znorm x).natAbs.Prime) : Odd (znorm x) := by
  have h0 := RectangleQuotientRankFactorization.znorm_nonneg x
  have he : ((znorm x).natAbs : ℤ) = znorm x := Int.natAbs_of_nonneg h0
  rcases hq.eq_two_or_odd' with h | h
  · exfalso
    apply RectangleQuotientRankFactorization.znorm_mod_three x
    rw [← he, h]; norm_num
  · rw [← he]; exact (Int.odd_coe_nat _).mpr h

lemma cast2_unit {x : ℤ × ℤ} (hq : (znorm x).natAbs.Prime) (i : Fin 3) (a : Fin 5) :
    cast2 (zmul (zpowζ i) (rep x a)) ≠ (0, 0) := by
  have hx := znorm_odd hq
  have hz : Odd (znorm (zmul (zpowζ i) (rep x a))) := by
    rw [znorm_zmul]
    have h1 : znorm (zpowζ i) = 1 := by fin_cases i <;> decide
    rw [h1, one_mul]
    fin_cases a
    · show Odd (znorm (1, 0)); exact ⟨0, by simp [znorm]⟩
    · exact hx
    · show Odd (znorm (zmul x x)); rw [znorm_zmul]; exact hx.mul hx
    · show Odd (znorm (zconj x)); rw [znorm_zconj]; exact hx
    · show Odd (znorm (zmul (zconj x) (zconj x))); rw [znorm_zmul, znorm_zconj]; exact hx.mul hx
  intro h0
  simp only [cast2, Prod.mk.injEq, cast2_even] at h0
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := h0
  rw [← Int.not_even_iff_odd] at hz
  apply hz
  simp only [znorm]
  rw [hc, hd]
  exact ⟨2 * (c ^ 2 - c * d + d ^ 2), by ring⟩

/-- **(S2) for `n = a²`, `B = 36·2^{6β}` with one split prime.** -/
theorem S2_twoPow (a : ℤ) (β : ℕ) (hβ : 1 ≤ β) (ha2 : Odd a) (ha3 : ¬ (3 : ℤ) ∣ a)
    (x : ℤ × ℤ) (hq : (znorm x).natAbs.Prime)
    (hsplit : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 9 * (2 ^ β) ^ 6 - a ^ 6 →
      p % 3 = 2 ∨ (p : ℤ) = znorm x)
    (htest : TestTwo x) : S2 (a ^ 2) (36 * (2 ^ β) ^ 6) := by
  intro t v w hprim hH hw
  have hκ : 2 * (36 * (2 ^ β) ^ 6) - 8 * (a ^ 2) ^ 3 = 8 * (9 * (2 ^ β) ^ 6 - a ^ 6) := by ring
  have hne : 9 * (2 ^ β) ^ 6 - a ^ 6 ≠ 0 := by
    intro h
    apply ha3
    exact Int.prime_three.dvd_of_dvd_pow (n := 6) ⟨3 * (2 ^ β) ^ 6, by linarith⟩
  have hκ0 : 2 * (36 * (2 ^ β) ^ 6) - 8 * (a ^ 2) ^ 3 ≠ 0 := by
    rw [hκ]; exact mul_ne_zero (by norm_num) hne
  have hin : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * (36 * (2 ^ β) ^ 6) - 8 * (a ^ 2) ^ 3 →
      p = 3 ∨ p % 3 = 2 ∨ (p : ℤ) = znorm x := by
    intro p hp hd
    rw [hκ] at hd
    right
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
    · left
      have h8 : p ∣ 8 := by exact_mod_cast h
      have h2 : p ∣ 2 ^ 3 := by simpa using h8
      rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)]
    · exact hsplit p hp h
  obtain ⟨s, γ, i, a', j, hdec⟩ := class_split hprim hH hw hκ0 x hq hin
  rw [zmul_assoc'] at hdec
  -- the 3-adic condition
  have hB₀ : ¬ (3 : ℤ) ∣ 4 * (2 ^ β) ^ 6 := by
    intro h
    rcases Int.prime_three.dvd_or_dvd h with h | h
    · exact absurd h (by decide)
    · have := Int.prime_three.dvd_of_dvd_pow (Int.prime_three.dvd_of_dvd_pow h)
      exact absurd this (by decide)
  have hH' : OnH (a ^ 2) (9 * (4 * (2 ^ β) ^ 6)) t v w := by
    unfold OnH at hH ⊢; linear_combination hH
  have hloc := local9' (e := zmul (zpowζ i) (rep x a'))
    (fun h => ha3 (Int.prime_three.dvd_of_dvd_pow h)) hB₀ hprim hH' hdec
  -- the 2-adic condition
  have hB2 : (2 : ℤ) ^ 8 ∣ 36 * (2 ^ β) ^ 6 := by
    obtain ⟨β', rfl⟩ : ∃ β', β = β' + 1 := ⟨β - 1, by omega⟩
    exact ⟨9 * (2 ^ β') ^ 6, by ring⟩
  have hl2 := local2 ha2.pow hB2 hprim hH
  have hγ2 : cast2 γ ≠ (0, 0) := by
    intro h0
    simp only [cast2, Prod.mk.injEq, cast2_even] at h0
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := h0
    have hγ : γ = (2 * c, 2 * d) := by ext <;> simp only <;> linarith
    have h1 : v - 2 * a ^ 2 * w =
        s * (zmul (zmul (zmul (zpowζ i) (rep x a')) (sqrt3pow j)) (zcube γ)).1 :=
      congrArg Prod.fst hdec
    have h8 : v - 2 * a ^ 2 * w = 8 * (s *
        (zmul (zmul (zmul (zpowζ i) (rep x a')) (sqrt3pow j)) (zcube (c, d))).1) := by
      rw [h1, hγ]; simp only [zmul, zcube]; ring
    rcases hl2 with ⟨ho, -⟩ | ⟨u₁, u₂, hu, ho, -⟩
    · rw [h8, ← Int.not_even_iff_odd] at ho
      exact ho ⟨4 * (s *
        (zmul (zmul (zmul (zpowζ i) (rep x a')) (sqrt3pow j)) (zcube (c, d))).1), by ring⟩
    · simp only [Prod.mk.injEq] at hu
      rw [h8] at hu
      rw [← Int.not_even_iff_odd] at ho
      exact ho ⟨2 * (s *
        (zmul (zmul (zmul (zpowζ i) (rep x a')) (sqrt3pow j)) (zcube (c, d))).1), by
        linarith [hu.1]⟩
  have hPe : cast2 (zmul (zmul (zmul (zpowζ i) (rep x a')) (sqrt3pow j)) (zcube γ)) =
      cast2 (zmul (zpowζ i) (rep x a')) := by
    rw [cast2_zmul, cast2_zmul (zmul (zpowζ i) (rep x a')), cast2_sqrt3, pmul2_one, zcube,
      cast2_zmul γ, cast2_zmul γ, f4_cube _ hγ2, pmul2_one]
  have he1 : cast2 (zmul (zpowζ i) (rep x a')) = (1, 0) := by
    rw [← hPe]
    apply unit_class_two (s := s)
    · rw [hPe]; exact cast2_unit hq i a'
    · have h1 : v - 2 * a ^ 2 * w =
          s * (zmul (zmul (zmul (zpowζ i) (rep x a')) (sqrt3pow j)) (zcube γ)).1 :=
        congrArg Prod.fst hdec
      have h2 : t + v =
          s * (zmul (zmul (zmul (zpowζ i) (rep x a')) (sqrt3pow j)) (zcube γ)).2 :=
        congrArg Prod.snd hdec
      rw [← h1, ← h2]; exact hl2
  -- combine with the residue test
  have hγ9 : cast9 γ = ((γ.1 : ZMod 9), (γ.2 : ZMod 9)) := rfl
  have hc : cast9 (zmul (zmul (zpowζ i) (rep x a')) (zcube γ)) =
      pmul (cast9 (zmul (zpowζ i) (rep x a'))) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9))) := by
    rw [cast9_zmul, cast9_zcube, hγ9]
  have hc1 : (((zmul (zmul (zpowζ i) (rep x a')) (zcube γ)).1 : ℤ) : ZMod 9) =
      (pmul (cast9 (zmul (zpowζ i) (rep x a'))) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9)))).1 :=
    congrArg Prod.fst hc
  have hc2 : (((zmul (zmul (zpowζ i) (rep x a')) (zcube γ)).2 : ℤ) : ZMod 9) =
      (pmul (cast9 (zmul (zpowζ i) (rep x a'))) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9)))).2 :=
    congrArg Prod.snd hc
  have ht := htest i a' (γ.1 : ZMod 9) (γ.2 : ZMod 9)
  rcases hloc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    push_cast at h1 h2
    rw [hc1] at h1 h2
    rw [hc2] at h2
    obtain ⟨h1', h2'⟩ := cancel9' _ _ _ h1 h2
    exact ht.1 h1' h2' he1
  · push_cast at h1 h2
    rw [hc1] at h1
    rw [hc2] at h2
    obtain ⟨h1', h2'⟩ := cancel9 _ _ _ h1 h2
    obtain ⟨rfl, rfl⟩ := (ht.2 h1' h2').resolve_right (not_not.mpr he1)
    refine ⟨s, γ, j, ?_⟩
    have e0 : zmul (zpowζ 0) (rep x 0) = (1, 0) := by simp [zpowζ, rep, zmul]
    have e1 : zmul ((1 : ℤ), (0 : ℤ)) (sqrt3pow j) = sqrt3pow j := by
      simp only [zmul]; ext <;> simp
    rw [hdec, e0, e1]

/-! ## The family `k = a/2^β` -/

/-- **Family theorem for `k = a/2^β`.** Let `a` be odd with `3 ∤ a`, and let `q = N(π)` be the
only prime `≡ 1 (mod 3)` dividing `9·2^{6β} − a⁶`. If 2 is not a cube modulo `q` and `π`
passes `TestTwo`, then `E(3, k³)` has no rational point with `X > 0`. -/
theorem family_twoPow (a : ℤ) (β : ℕ) (hβ : 1 ≤ β) (ha2 : Odd a) (ha3 : ¬ (3 : ℤ) ∣ a)
    (x : ℤ × ℤ) (hq : (znorm x).natAbs.Prime) (hdvd : znorm x ∣ 9 * (2 ^ β) ^ 6 - a ^ 6)
    (hsplit : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 9 * (2 ^ β) ^ 6 - a ^ 6 →
      p % 3 = 2 ∨ (p : ℤ) = znorm x)
    (h2 : ¬ ∃ r : ZMod (znorm x).natAbs, r ^ 3 = 2) (htest : TestTwo x) :
    ¬ RectangleQuotient.PositivePoint 3 (((a : ℚ) / 2 ^ β) ^ 3) := by
  have hqz : ((znorm x).natAbs : ℤ) = znorm x :=
    Int.natAbs_of_nonneg (RectangleQuotientRankFactorization.znorm_nonneg x)
  have hqd : ((znorm x).natAbs : ℤ) ∣ 9 * (2 ^ β) ^ 6 - a ^ 6 := by rw [hqz]; exact hdvd
  have h3a : ¬ (3 : ℤ) ∣ 9 * (2 ^ β) ^ 6 - a ^ 6 := by
    intro h
    apply ha3
    have e : a ^ 6 = 3 * (3 * (2 ^ β) ^ 6) - (9 * (2 ^ β) ^ 6 - a ^ 6) := by ring
    exact Int.prime_three.dvd_of_dvd_pow (n := 6) (by rw [e]; exact dvd_sub (dvd_mul_right _ _) h)
  have hq2 : (znorm x).natAbs ≠ 2 := by
    intro h
    apply RectangleQuotientRankFactorization.znorm_mod_three x
    rw [← hqz, h]; norm_num
  have hq3 : (znorm x).natAbs ≠ 3 := by
    intro h
    rw [h] at hqd
    exact h3a (by exact_mod_cast hqd)
  have hqa : ¬ ((znorm x).natAbs : ℤ) ∣ a := by
    intro h
    have hq' := Nat.prime_iff_prime_int.mp hq
    have h9 : ((znorm x).natAbs : ℤ) ∣ 3 ^ 2 * 2 ^ (6 * β) := by
      have e : (3 : ℤ) ^ 2 * 2 ^ (6 * β) = (9 * (2 ^ β) ^ 6 - a ^ 6) + a ^ 5 * a := by ring
      rw [e]; exact dvd_add hqd (dvd_mul_of_dvd_right h _)
    rcases hq'.dvd_or_dvd h9 with h | h
    · have h3 : (znorm x).natAbs ∣ 3 := by exact_mod_cast hq'.dvd_of_dvd_pow h
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
    · have h2' : (znorm x).natAbs ∣ 2 := by exact_mod_cast hq'.dvd_of_dvd_pow h
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2')
  have hS1 := S1_twoPow a β hq hq2 hq3 hqa hqd h2
  have hS2 := S2_twoPow a β hβ ha2 ha3 x hq hsplit htest
  have ha0 : a ≠ 0 := by rintro rfl; exact ha3 (dvd_zero 3)
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  have hα : N ((3 * ((a ^ 2 : ℤ) : ℚ)) / 3) ≤ 1 := by
    rw [show (3 * ((a ^ 2 : ℤ) : ℚ)) / 3 = ((a ^ 2 : ℤ) : ℚ) by ring]
    exact padicNorm.of_int _
  have hβ' : N (((36 * (2 ^ β) ^ 6 : ℤ) : ℚ) / 9) = 1 := by
    refine N_unit (4 * (2 ^ β) ^ 6) ?_ (by push_cast; ring)
    intro h
    rcases Int.prime_three.dvd_or_dvd h with h | h
    · exact absurd h (by decide)
    · have := Int.prime_three.dvd_of_dvd_pow (Int.prime_three.dvd_of_dvd_pow h)
      exact absurd this (by decide)
  have hne : (a : ℚ) ^ 6 - 9 * ((2 : ℚ) ^ β) ^ 6 ≠ 0 := by
    intro h
    apply h3a
    refine ⟨0, ?_⟩
    have : ((9 * (2 ^ β) ^ 6 - a ^ 6 : ℤ) : ℚ) = 0 := by push_cast; linarith
    exact_mod_cast this
  have hΔ : (Wab (3 * ((a ^ 2 : ℤ) : ℚ)) ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ)).Δ ≠ 0 := by
    rw [disc_eq]
    have e : (16 * ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ) ^ 3 *
        (4 * (3 * ((a ^ 2 : ℤ) : ℚ)) ^ 3 - 27 * ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ))) =
        16 * (36 * ((2 : ℚ) ^ β) ^ 6) ^ 3 * (108 * ((a : ℚ) ^ 6 - 9 * ((2 : ℚ) ^ β) ^ 6)) := by
      push_cast; ring
    rw [e]
    exact mul_ne_zero (by positivity) (mul_ne_zero (by norm_num) hne)
  unfold RectangleQuotient.PositivePoint
  rintro ⟨X, Y, hX, hXY⟩
  have hb : ((2 : ℚ) ^ β) ≠ 0 := by positivity
  have e : (Y * ((2 : ℚ) ^ β) ^ 9 / (a : ℚ) ^ 3) ^ 2 -
      f (3 * ((a ^ 2 : ℤ) : ℚ)) ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ)
        (X * ((2 : ℚ) ^ β) ^ 6 / (a : ℚ) ^ 2) =
      (Y ^ 2 - (X ^ 3 + (3 * ((a : ℚ) / 2 ^ β) ^ 3 * X + 4 * ((a : ℚ) / 2 ^ β) ^ 3 * 3 ^ 2) ^ 2)) *
        ((2 : ℚ) ^ β) ^ 18 / (a : ℚ) ^ 6 := by
    simp only [f]; push_cast
    field_simp
    ring
  have e0 : (Y * ((2 : ℚ) ^ β) ^ 9 / (a : ℚ) ^ 3) ^ 2 -
      f (3 * ((a ^ 2 : ℤ) : ℚ)) ((36 * (2 ^ β) ^ 6 : ℤ) : ℚ)
        (X * ((2 : ℚ) ^ β) ^ 6 / (a : ℚ) ^ 2) = 0 := by
    rw [e]
    apply div_eq_zero_iff.mpr; left
    apply mul_eq_zero.mpr; left
    linear_combination hXY
  have hx0 := no_point hα hβ' hΔ hS1 hS2 (sub_eq_zero.mp e0)
  exact div_ne_zero (mul_ne_zero hX.ne' (by positivity)) (pow_ne_zero 2 haq) hx0

/-- Euler's criterion for 2. -/
lemma two_not_cube {q : ℕ} (hq : q.Prime) (h3 : q % 3 = 1) (hq2 : q ≠ 2)
    (h : 2 ^ ((q - 1) / 3) % q ≠ 1) : ¬ ∃ r : ZMod q, r ^ 3 = 2 := by
  have h' := not_cube_of_euler hq h3 (c := 2)
    (fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)) h
  push_cast at h'
  exact h'

/-! ## New exclusions -/

theorem testTwo_367 : TestTwo (22, 9) := by unfold TestTwo; decide +kernel

theorem testTwo_73 : TestTwo (9, 1) := by unfold TestTwo; decide +kernel

theorem testTwo_193 : TestTwo (16, 7) := by unfold TestTwo; decide +kernel

/-- **`k = 7/2`.** `9·2⁶ − 7⁶ = −11·29·367`, with `367 = N(22 + 9ζ)` and 2 not a cube mod 367. -/
theorem no_positivePoint_3_343_8 : ¬ RectangleQuotient.PositivePoint 3 (343 / 8) := by
  have hz : (znorm (22, 9)).natAbs = 367 := by norm_num [znorm]
  have h := family_twoPow 7 1 le_rfl ⟨3, by norm_num⟩ (by decide) (22, 9) (by rw [hz]; norm_num)
    (by norm_num [znorm])
    (fun p hp hd => split_of_factors [11, 29, 367]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd)
    (by rw [hz]; exact two_not_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    testTwo_367
  norm_num at h
  exact h

/-- **`k = 23/2`.** `9·2⁶ − 23⁶ = −73·167·12143`, with `73 = N(9 + ζ)`. -/
theorem no_positivePoint_3_12167_8 : ¬ RectangleQuotient.PositivePoint 3 (12167 / 8) := by
  have hz : (znorm (9, 1)).natAbs = 73 := by norm_num [znorm]
  have h := family_twoPow 23 1 le_rfl ⟨11, by norm_num⟩ (by decide) (9, 1) (by rw [hz]; norm_num)
    (by norm_num [znorm])
    (fun p hp hd => split_of_factors [73, 167, 12143]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd)
    (by rw [hz]; exact two_not_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    testTwo_73
  norm_num at h
  exact h

/-- **`k = 1/4`.** `9·4⁶ − 1 = 191·193`, with `193 = N(16 + 7ζ)`. -/
theorem no_positivePoint_3_1_64 : ¬ RectangleQuotient.PositivePoint 3 (1 / 64) := by
  have hz : (znorm (16, 7)).natAbs = 193 := by norm_num [znorm]
  have h := family_twoPow 1 2 (by norm_num) ⟨0, by norm_num⟩ (by decide) (16, 7)
    (by rw [hz]; norm_num) (by norm_num [znorm])
    (fun p hp hd => split_of_factors [191, 193]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd)
    (by rw [hz]; exact two_not_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    testTwo_193
  norm_num at h
  exact h

/-- Scaled forms: `¬ PositivePoint 24 343`, `¬ PositivePoint 24 12167`, `¬ PositivePoint 192 1`. -/
theorem no_positivePoint_24_343 : ¬ RectangleQuotient.PositivePoint 24 343 := fun h => by
  have := positivePoint_scale (l := 1 / 8) (by norm_num) h
  norm_num at this
  exact no_positivePoint_3_343_8 this

theorem no_positivePoint_24_12167 : ¬ RectangleQuotient.PositivePoint 24 12167 := fun h => by
  have := positivePoint_scale (l := 1 / 8) (by norm_num) h
  norm_num at this
  exact no_positivePoint_3_12167_8 this

theorem no_positivePoint_192_1 : ¬ RectangleQuotient.PositivePoint 192 1 := fun h => by
  have := positivePoint_scale (l := 1 / 64) (by norm_num) h
  norm_num at this
  exact no_positivePoint_3_1_64 this

/-- Ratios `24/343` and `343/24` are impossible in every sorted rational cube grid. -/
theorem grid_24_343 {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 24 / 343 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 343 / 24 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) no_positivePoint_24_343 hx hik hjl

/-- Ratios `24/12167` and `12167/24` are impossible in every sorted rational cube grid. -/
theorem grid_24_12167 {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 24 / 12167 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 12167 / 24 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) no_positivePoint_24_12167 hx hik hjl

/-- Ratios `192` and `1/192` are impossible in every sorted rational cube grid. -/
theorem grid_192 {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 192 / 1 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 1 / 192 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) no_positivePoint_192_1 hx hik hjl

/-- `0, 24, 343, 367` is a minimal non-realizable offset set. -/
theorem minimal_0_24_343 :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 24 343) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 24 343, ShapeTranslate.Realizable s := by
  have h := RectangleProperSubsets.minimal (o := 0) (m := 24) (n := 343) (L := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl no_positivePoint_24_343)
  simpa using h

/-- `0, 24, 12167, 12191` is a minimal non-realizable offset set. -/
theorem minimal_0_24_12167 :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 24 12167) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 24 12167, ShapeTranslate.Realizable s := by
  have h := RectangleProperSubsets.minimal (o := 0) (m := 24) (n := 12167) (L := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl no_positivePoint_24_12167)
  simpa using h

/-- `0, 1, 192, 193` is a minimal non-realizable offset set. -/
theorem minimal_0_1_192 :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 1 192) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 1 192, ShapeTranslate.Realizable s := by
  have h := RectangleProperSubsets.minimal (o := 0) (m := 1) (n := 192) (L := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr no_positivePoint_192_1)
  simpa using h

end OMA.SemiMagicCubes.RatioRationalParameter

#print axioms OMA.SemiMagicCubes.RatioRationalParameter.positivePoint_scale
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.positivePoint_3_eighth
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.positivePoint_24_1
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.not_S1_control
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.grid_24_of
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.cube_of_norm_zero
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.twisted_point
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.S1_twoPow
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.local9'
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.local2
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.S2_twoPow
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.family_twoPow
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.testTwo_367
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.testTwo_73
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.testTwo_193
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.no_positivePoint_3_343_8
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.no_positivePoint_3_12167_8
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.no_positivePoint_3_1_64
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.grid_24_343
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.grid_24_12167
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.grid_192
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.minimal_0_24_343
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.minimal_0_24_12167
#print axioms OMA.SemiMagicCubes.RatioRationalParameter.minimal_0_1_192
