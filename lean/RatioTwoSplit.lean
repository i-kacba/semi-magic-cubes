import RatioSplitCensus

/-!
# Two split primes: the rescaled descent for `E(3, k³)`

Continues `RatioDescentFamily`, `RatioSplitFamily` and `RatioSplitCensus` (`m = 3`, `n = k³`,
`3 ∤ k`). The first values `k ≤ 400` left open by the census with two passing split primes are
`k = 91 = 7·13` and `k = 364 = 2²·7·13`.

**Rescaling.** `(X, Y) ↦ (X/k², Y/k³)` maps `E(3, k³) : Y² = X³ + (3k³X + 36k³)²` onto
`E' : y² = x³ + (3k²x + 36)²`, the curve `Wab (3n) b` with `n = k²`, `b = 36`.
* The descent of `RatioDescentFamily` runs unchanged on `E'`: `no_point` with its two Selmer
  conditions, plus the uniform 3-adic termination (`‖k²‖₃ ≤ 1`, `‖36/9‖₃ = 1`).
* Its constant is `κ' = 2b − 8n³ = 8(9 − k⁶)`, while the unscaled descent has
  `κ = 8k³(9 − k⁶)`.
* So the primes of `k` never enter. For `k = 91` and `k = 364` the split primes 7 and 13 are
  primes of good reduction of `E'`. They appeared in `κ` only through the scaling `n = k³`.

**Results.**
* `S1_square`: `(S1)` for `(k², 36)` and every `3 ∤ k`, by `delta_val_crit`:
  `v_p(6k²) + v_p(12/k²) = v_p(6) + v_p(12) ∈ {0, 3}`.
* `S2_square`: `(S2)` for `(k², 36)` when every prime of `9 − k⁶` is `≡ 2 (mod 3)`
  (`class_inert`, `local3` with `9 ∣ 36`).
* `family_three_square`: under these hypotheses `¬ PositivePoint 3 (k³)`, with grid and minimal
  rectangle forms.
  * Its hypothesis constrains only `9 − k⁶`, never `k`.
  * It subsumes `family_three_cube`.
* `k = 91` (`3/753571`) and `k = 364` (`3/48228544`): the quotient has no positive point, the ratio
  and its reciprocal are excluded in every sorted rational cube grid, and the rectangle
  `0, 3, k³, k³ + 3` is minimal non-realizable.

**Census for `1 ≤ k ≤ 400`, `3 ∤ k`.**
* `square_complete`: `InertSq k ↔ k ∈ squareKs` (40 values).
  * Members carry factorizations of `9 − k⁶`.
  * Each of the other 227 values carries a prime `≡ 1 (mod 3)` dividing `9 − k⁶`.
* `squareKs_contains`: the list contains `inertMembers` and the single-split list `splitKs`.
  Five values are new: `91, 151, 268, 271, 364`.

**Why `Test9` never helped beyond this (proved on the census primes only).**
* `cube_of_dvd`: if a prime `q` divides `9 − k⁶`, then `k³ ≡ ±3`, so 3 is a cube mod `q`.
* `test9_fails_of_dvd`: for every census prime `q = N(π)` dividing some `9 − k⁶`, `Test9 π`
  fails. This combines `cube_of_dvd` with `RatioSplitCensus.cubic_match`.

The data blocks are output of [ratio_two_split.py](ratio_two_split.py) `lean`. Lean re-checks
all of them.
-/

namespace OMA.SemiMagicCubes.RatioTwoSplit

open RectangleQuotientRankDual RatioDescentFamily RatioSplitFamily RatioSplitCensus
open RatioThreeTripling (N_unit)

local notation "N" => padicNorm 3

/-! ## The rescaled descent -/

/-- **(S1) for `n = k²`, `b = 36`.** Every prime `p ≠ 3` passes the valuation criterion. Since
`2b = 72 = 9·2³`, the classes `3^i` are those of `(2b)^{2i}`. -/
theorem S1_square (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k) : S1 (k ^ 2) 36 := by
  intro x y heq hx
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero 3)
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  have hn : ((k ^ 2 : ℤ) : ℚ) ≠ 0 := by push_cast; exact pow_ne_zero 2 hkq
  have hb : ((36 : ℤ) : ℚ) ≠ 0 := by norm_num
  have hr : ((36 : ℤ) : ℚ) / (3 * ((k ^ 2 : ℤ) : ℚ)) = 12 / (k : ℚ) ^ 2 := by
    push_cast; field_simp; ring
  have h6 : (6 : ℚ) * ((k ^ 2 : ℤ) : ℚ) = 6 * (k : ℚ) ^ 2 := by push_cast; ring
  have hA : y - 3 * ((k ^ 2 : ℤ) : ℚ) * x - ((36 : ℤ) : ℚ) ≠ 0 := by
    have hAB : (y - 3 * ((k ^ 2 : ℤ) : ℚ) * x - ((36 : ℤ) : ℚ)) *
        (y + 3 * ((k ^ 2 : ℤ) : ℚ) * x + ((36 : ℤ) : ℚ)) = x ^ 3 := by
      simp only [f] at heq; linear_combination heq
    intro h; exact pow_ne_zero 3 hx (by rw [← hAB, h, zero_mul])
  obtain ⟨i, U, hi, hU⟩ := RatioThreeDescent.rat_cube hA fun p hp hp3 => by
    have := Fact.mk hp
    have hvk : 0 ≤ padicValRat p (k : ℚ) := by
      rw [padicValRat.of_int]; exact_mod_cast Nat.zero_le _
    have v6 : padicValRat p (6 * (k : ℚ) ^ 2) = padicValRat p 6 + 2 * padicValRat p (k : ℚ) := by
      rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hkq), padicValRat.pow]; push_cast; ring
    have v12 : padicValRat p (12 / (k : ℚ) ^ 2) =
        padicValRat p 12 - 2 * padicValRat p (k : ℚ) := by
      rw [padicValRat.div (by norm_num) (pow_ne_zero 2 hkq), padicValRat.pow]; push_cast; ring
    refine delta_val_crit hn hb heq hx ?_ ?_ <;> rw [hr, h6, v6, v12]
    · by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨w6, w12⟩ := RatioThreeDescent.vp_two
        rw [w6, w12]; omega
      · obtain ⟨w6, w12⟩ := RatioThreeDescent.vp_small hp2 hp3
        rw [w6, w12]; omega
    · by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨w6, w12⟩ := RatioThreeDescent.vp_two
        rw [w6, w12]; omega
      · obtain ⟨w6, w12⟩ := RatioThreeDescent.vp_small hp2 hp3
        rw [w6, w12]; omega
  interval_cases i
  · exact ⟨0, by norm_num, U, by rw [hU]; ring⟩
  · exact ⟨2, by norm_num, U / 12, by rw [hU]; push_cast; ring⟩
  · exact ⟨1, by norm_num, U / 2, by rw [hU]; push_cast; ring⟩

lemma k6_ne {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) : k ^ 6 ≠ 9 := fun h =>
  hk (Int.prime_three.dvd_of_dvd_pow (n := 6) ⟨3, by rw [h]; norm_num⟩)

/-- **(S2) for `n = k²`, `b = 36`**, when `9 − k⁶` has no prime `≡ 1 (mod 3)`: the constant is
`κ' = 8(9 − k⁶)`, so `class_inert` and `local3` apply. -/
theorem S2_square (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k)
    (hinert : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 9 - k ^ 6 → p % 3 = 2) : S2 (k ^ 2) 36 := by
  intro t v w hprim hH hw
  have hκ : 2 * 36 - 8 * (k ^ 2) ^ 3 = 8 * (9 - k ^ 6) := by ring
  have hκ0 : 2 * 36 - 8 * (k ^ 2) ^ 3 ≠ 0 := by
    rw [hκ]; exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (k6_ne hk).symm)
  have hin : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * 36 - 8 * (k ^ 2) ^ 3 → p = 3 ∨ p % 3 = 2 := by
    intro p hp hd
    rw [hκ] at hd
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    right
    rcases hpz.dvd_or_dvd hd with h | h
    · have h8 : p ∣ 8 := by exact_mod_cast h
      have h2 : p ∣ 2 ^ 3 := by simpa using h8
      rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)]
    · exact hinert p hp h
  obtain ⟨s, γ, i, j, hdec⟩ := class_inert hprim hH hw hκ0 hin
  have hi := local3 (b := 36) (fun h => hk (Int.prime_three.dvd_of_dvd_pow h)) ⟨4, by norm_num⟩
    hprim hH hdec
  subst hi
  rw [RatioThreeDescent.e54_zero'] at hdec
  exact ⟨s, γ, j, hdec⟩

/-- **Family theorem, rescaled.** If `3 ∤ k` and every prime factor of `9 − k⁶` is
`≡ 2 (mod 3)`, then `E(3, k³)` has no rational point with `X > 0`. Nothing is assumed about the
primes of `k`. -/
theorem family_three_square (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k)
    (hinert : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 9 - k ^ 6 → p % 3 = 2) :
    ¬ RectangleQuotient.PositivePoint 3 ((k : ℚ) ^ 3) := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero 3)
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  have hα : N ((3 * ((k ^ 2 : ℤ) : ℚ)) / 3) ≤ 1 := by
    rw [show (3 * ((k ^ 2 : ℤ) : ℚ)) / 3 = ((k ^ 2 : ℤ) : ℚ) by ring]
    exact padicNorm.of_int _
  have hβ : N (((36 : ℤ) : ℚ) / 9) = 1 := N_unit 4 (by decide) (by norm_num)
  have hΔ : (Wab (3 * ((k ^ 2 : ℤ) : ℚ)) ((36 : ℤ) : ℚ)).Δ ≠ 0 := by
    rw [disc_eq]
    have e : (16 * ((36 : ℤ) : ℚ) ^ 3 * (4 * (3 * ((k ^ 2 : ℤ) : ℚ)) ^ 3 - 27 * ((36 : ℤ) : ℚ))) =
        ((16 * 36 ^ 3 * (108 * (k ^ 6 - 9)) : ℤ) : ℚ) := by push_cast; ring
    rw [e]
    exact_mod_cast mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (k6_ne hk)))
  unfold RectangleQuotient.PositivePoint
  rintro ⟨X, Y, hX, hXY⟩
  have e : (Y / (k : ℚ) ^ 3) ^ 2 -
      f (3 * ((k ^ 2 : ℤ) : ℚ)) ((36 : ℤ) : ℚ) (X / (k : ℚ) ^ 2) =
      (Y ^ 2 - (X ^ 3 + (3 * (k : ℚ) ^ 3 * X + 4 * (k : ℚ) ^ 3 * 3 ^ 2) ^ 2)) / (k : ℚ) ^ 6 := by
    simp only [f]; push_cast; field_simp; ring
  have e0 : (Y / (k : ℚ) ^ 3) ^ 2 -
      f (3 * ((k ^ 2 : ℤ) : ℚ)) ((36 : ℤ) : ℚ) (X / (k : ℚ) ^ 2) = 0 := by
    rw [e]; apply div_eq_zero_iff.mpr; left; linear_combination hXY
  exact div_ne_zero hX.ne' (pow_ne_zero 2 hkq)
    (no_point hα hβ hΔ (S1_square k hk) (S2_square k hk hinert) (sub_eq_zero.mp e0))

/-- Grid form: for such `k > 0`, ratios `3/k³` and `k³/3` are impossible in every sorted
rational cube grid. -/
theorem grid_three_square (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k) (hkpos : 0 < k)
    (hinert : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 9 - k ^ 6 → p % 3 = 2)
    {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x) {i k' j l : Fin 3}
    (hik : i < k') (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k' j ^ 3 - x i j ^ 3) ≠ 3 / (k : ℚ) ^ 3 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k' j ^ 3 - x i j ^ 3) ≠ (k : ℚ) ^ 3 / 3 :=
  RectangleGapRatio.excluded (by norm_num) (pow_pos (by exact_mod_cast hkpos) 3)
    (family_three_square k hk hinert) hx hik hjl

/-- Minimal-rectangle form: for such `k ≥ 2`, `0, 3, k³, k³ + 3` is minimal non-realizable. -/
theorem minimal_three_square (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k) (hk2 : 2 ≤ k)
    (hinert : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 9 - k ^ 6 → p % 3 = 2) :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 3 ((k : ℚ) ^ 3)) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 3 ((k : ℚ) ^ 3), ShapeTranslate.Realizable s :=
  minimal_of_noPoint hk2 (family_three_square k hk hinert)

/-! ## The two-split targets `k = 91` and `k = 364` -/

/-- **`k = 91 = 7·13`: ratio `3/753571`.** `9 − 91⁶ = −2⁶·23549·376787`. The split primes 7 and
13 of `k` do not occur in `κ'`. -/
theorem no_positivePoint_3_753571 : ¬ RectangleQuotient.PositivePoint 3 753571 := by
  have h := family_three_square 91 (by decide) fun p hp hd =>
    inert_of_factors [2, 2, 2, 2, 2, 2, 23549, 376787]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  norm_num at h
  exact h

/-- **`k = 364 = 2²·7·13`: ratio `3/48228544`.** `9 − 364⁶ = −17·59·817433·2836973`. -/
theorem no_positivePoint_3_48228544 : ¬ RectangleQuotient.PositivePoint 3 48228544 := by
  have h := family_three_square 364 (by decide) fun p hp hd =>
    inert_of_factors [17, 59, 817433, 2836973]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  norm_num at h
  exact h

/-- Ratios `3/753571` and `753571/3` are impossible in every sorted rational cube grid. -/
theorem grid_3_753571 {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 3 / 753571 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 753571 / 3 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) no_positivePoint_3_753571 hx hik hjl

/-- Ratios `3/48228544` and `48228544/3` are impossible in every sorted rational cube grid. -/
theorem grid_3_48228544 {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 3 / 48228544 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 48228544 / 3 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) no_positivePoint_3_48228544 hx hik hjl

/-- `0, 3, 753571, 753574` is a minimal non-realizable offset set. -/
theorem minimal_0_3_753571 :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 3 753571) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 3 753571, ShapeTranslate.Realizable s := by
  have h := minimal_of_noPoint (k := 91) (by norm_num)
    (by norm_num; exact no_positivePoint_3_753571)
  norm_num at h
  exact h

/-- `0, 3, 48228544, 48228547` is a minimal non-realizable offset set. -/
theorem minimal_0_3_48228544 :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 3 48228544) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 3 48228544, ShapeTranslate.Realizable s := by
  have h := minimal_of_noPoint (k := 364) (by norm_num)
    (by norm_num; exact no_positivePoint_3_48228544)
  norm_num at h
  exact h

/-! ## Census for `k ≤ 400` -/

/-- The criterion of `family_three_square`. -/
def InertSq (k : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 9 - k ^ 6 → p % 3 = 2

/-- `(k, factorization of |9 − k⁶|)` for the 40 members `k ≤ 400`. -/
def squareMembers : List (ℤ × List ℕ) :=
   [(1, [2, 2, 2]), (2, [5, 11]), (7, [2, 2, 2, 5, 17, 173]), (11, [2, 2, 2, 2, 2, 23, 29, 83]),
    (13, [2, 2, 2, 2, 5, 5, 11, 1097]), (17, [2, 2, 2, 5, 491, 1229]),
    (23, [2, 2, 2, 5, 1217, 3041]), (26, [17573, 17579]), (28, [5, 47, 467, 4391]),
    (31, [2, 2, 2, 11, 677, 14897]), (35, [2, 2, 2, 2, 11, 23, 233, 1949]),
    (37, [2, 2, 2, 2, 2, 2, 5, 5, 1013, 1583]), (41, [2, 2, 2, 17, 2027, 17231]),
    (46, [11, 131, 743, 8849]), (62, [5, 5, 9533, 238331]), (74, [405221, 405227]),
    (80, [23, 113, 197, 511997]), (82, [5, 107, 5153, 110273]), (86, [11, 53, 1091, 636059]),
    (91, [2, 2, 2, 2, 2, 2, 23549, 376787]), (97, [2, 2, 2, 5, 11, 401, 569, 8297]),
    (109, [2, 2, 2, 2, 17, 41, 929, 161879]), (151, [2, 2, 2, 881, 977, 1721477]),
    (163, [2, 2, 2, 2, 5, 5, 5, 11, 17, 29, 1019, 1697]),
    (173, [2, 2, 2, 2, 5, 23, 112559, 129443]), (208, [5, 293, 30713, 1799783]),
    (224, [11239421, 11239427]), (227, [2, 2, 2, 2, 5, 617, 9479, 292427]),
    (257, [2, 2, 2, 5, 1697459, 4243649]), (268, [5, 233, 82613, 3849767]),
    (271, [2, 2, 2, 2111, 2357, 9951257]), (290, [71, 431, 797, 24389003]),
    (293, [2, 2, 2, 2, 2, 2, 5, 1823, 6899, 157211]), (334, [23, 191, 195077, 1619987]),
    (343, [2, 2, 2, 5, 11, 83, 121547, 366851]), (364, [17, 59, 817433, 2836973]),
    (373, [2, 2, 2, 2, 2, 5, 648689, 25947557]), (377, [2, 2, 2, 5, 5358263, 13395659]),
    (382, [5, 137, 406883, 11148593]), (395, [2, 2, 2, 2, 2, 29, 47, 317, 419, 655637])]

def squareKs : List ℤ := squareMembers.map Prod.fst

theorem squareKs_eq : squareKs = [1, 2, 7, 11, 13, 17, 23, 26, 28, 31, 35, 37, 41, 46, 62, 74,
    80, 82, 86, 91, 97, 109, 151, 163, 173, 208, 224, 227, 257, 268, 271, 290, 293, 334, 343,
    364, 373, 377, 382, 395] := rfl

/-- `(k, q)`: a prime `q ≡ 1 (mod 3)` dividing `9 − k⁶`. -/
def squareWitnesses : List (ℤ × ℕ) :=
   [(4, 61), (5, 61), (8, 103), (10, 997), (14, 67), (16, 4093), (19, 73), (20, 151), (22, 10651),
    (25, 73), (29, 3049), (32, 6553), (34, 39301), (38, 439), (40, 63997), (43, 4969), (44, 103),
    (47, 51913), (49, 67), (50, 523), (52, 61), (53, 67), (55, 2029), (56, 61), (58, 499),
    (59, 103), (61, 1669), (64, 262147), (65, 61), (67, 73), (68, 7669), (70, 61), (71, 67),
    (73, 367), (76, 438979), (77, 643), (79, 73), (83, 71473), (85, 67), (88, 523), (89, 352483),
    (92, 73), (94, 830587), (95, 103), (98, 73), (100, 757), (101, 515149), (103, 273181),
    (104, 48907), (106, 1191013), (107, 367), (110, 5179), (112, 56197), (113, 61), (115, 151),
    (116, 67), (118, 61), (119, 38299), (121, 73), (122, 5233), (124, 1906621), (125, 244141),
    (127, 61), (128, 2713), (130, 67), (131, 61), (133, 919), (134, 218737), (136, 499),
    (137, 15679), (139, 103), (140, 73), (142, 2863291), (143, 1531), (145, 193), (146, 27541),
    (148, 67), (149, 1653973), (152, 67), (154, 271), (155, 116371), (157, 2131), (158, 788863),
    (160, 14173), (161, 3967), (164, 991), (166, 193), (167, 787), (169, 51349), (170, 103),
    (172, 193), (175, 2269), (176, 727), (178, 61), (179, 61), (181, 370609), (182, 1205713),
    (184, 6229501), (185, 54583), (187, 61), (188, 61), (190, 6858997), (191, 42487), (193, 1879),
    (194, 73), (196, 727), (197, 67), (199, 1970149), (200, 73), (202, 8242411), (203, 643),
    (205, 67), (206, 8893), (209, 4564663), (211, 69073), (212, 3049), (214, 103), (215, 67),
    (217, 1117), (218, 941839), (220, 193), (221, 1249), (223, 1108957), (226, 1093), (229, 545863),
    (230, 1759), (232, 60913), (233, 5227), (235, 61), (236, 29671), (238, 73), (239, 61),
    (241, 193), (242, 103), (244, 73), (245, 6709), (247, 271), (248, 61), (250, 67), (251, 1021),
    (253, 61), (254, 67), (256, 1549), (259, 1609), (260, 367), (262, 3847), (263, 96763),
    (265, 103), (266, 151), (269, 2433139), (272, 67), (274, 20570821), (275, 2599609), (277, 613),
    (278, 30649), (280, 21951997), (281, 11094019), (283, 2266519), (284, 2082391), (286, 67),
    (287, 787), (289, 50497), (292, 1021), (295, 271), (296, 61), (298, 73), (299, 619), (301, 61),
    (302, 5508721), (304, 547), (305, 120223), (307, 1597), (308, 1399), (310, 61), (311, 73),
    (313, 306643), (314, 61), (316, 31554493), (317, 67), (319, 8115439), (320, 619), (322, 151),
    (323, 4212283), (325, 536377), (326, 3733), (328, 757), (329, 577), (331, 67), (332, 3326761),
    (335, 3343), (337, 9568189), (338, 151), (340, 73), (341, 19825909), (344, 12757), (346, 73),
    (347, 15361), (349, 67), (350, 2522059), (352, 439), (353, 67), (355, 9973), (356, 446713),
    (358, 151), (359, 73), (361, 61), (362, 61), (365, 193), (367, 2713), (368, 103), (370, 61),
    (371, 61), (374, 168211), (376, 103), (379, 13291), (380, 20107), (383, 137029), (385, 523),
    (386, 307), (388, 67), (389, 29431933), (391, 563929), (392, 1009), (394, 61162987), (397, 151),
    (398, 67), (400, 661)]

def fp₁ : List ℕ :=
   [2, 17, 41, 59, 107, 137, 197, 317, 431, 569, 743, 929, 1019, 1217, 1697, 2027, 3041, 6899, 9479,
    17231, 23549, 110273, 129443, 195077, 366851, 405227, 636059, 817433, 1721477, 3849767, 9951257,
    11239427, 25947557]

def fp₂ : List ℕ :=
   [5, 23, 47, 71, 113, 173, 233, 401, 467, 617, 797, 977, 1091, 1229, 1823, 2111, 4391, 8297, 9533,
    17573, 30713, 112559, 157211, 238331, 376787, 406883, 648689, 1619987, 1799783, 4243649,
    11148593, 13395659]

def fp₃ : List ℕ :=
   [11, 29, 53, 83, 131, 191, 293, 419, 491, 677, 881, 1013, 1097, 1583, 1949, 2357, 5153, 8849,
    14897, 17579, 82613, 121547, 161879, 292427, 405221, 511997, 655637, 1697459, 2836973, 5358263,
    11239421, 24389003]

def wq₁ : List ℕ :=
   [61, 103, 271, 439, 547, 619, 727, 919, 1009, 1117, 1531, 1609, 1879, 2269, 3343, 3967, 5179,
    6553, 8893, 12757, 15361, 27541, 38299, 48907, 51913, 60913, 71473, 120223, 218737, 273181,
    370609, 515149, 563929, 941839, 1205713, 1970149, 2433139, 2863291, 4564663, 6858997, 9568189,
    20570821, 31554493]

def wq₂ : List ℕ :=
   [67, 151, 307, 499, 577, 643, 757, 991, 1021, 1249, 1549, 1669, 2029, 2713, 3733, 4093, 5227,
    6709, 9973, 13291, 15679, 29671, 39301, 50497, 54583, 63997, 96763, 137029, 244141, 306643,
    438979, 536377, 788863, 1108957, 1653973, 2082391, 2522059, 3326761, 5508721, 8115439, 11094019,
    21951997, 61162987]

def wq₃ : List ℕ :=
   [73, 193, 367, 523, 613, 661, 787, 997, 1093, 1399, 1597, 1759, 2131, 3049, 3847, 4969, 5233,
    7669, 10651, 14173, 20107, 30649, 42487, 51349, 56197, 69073, 116371, 168211, 262147, 352483,
    446713, 545863, 830587, 1191013, 1906621, 2266519, 2599609, 4212283, 6229501, 8242411, 19825909,
    29431933]

/-- The prime factors of the member factorizations. -/
def factorPrimes : List ℕ := fp₁ ++ fp₂ ++ fp₃

/-- The witness primes. -/
def witnessPrimesSq : List ℕ := wq₁ ++ wq₂ ++ wq₃

lemma fp₁_prime : ∀ p ∈ fp₁, p.Prime := by
  intro p hp; simp only [fp₁] at hp; fin_cases hp <;> norm_num

lemma fp₂_prime : ∀ p ∈ fp₂, p.Prime := by
  intro p hp; simp only [fp₂] at hp; fin_cases hp <;> norm_num

lemma fp₃_prime : ∀ p ∈ fp₃, p.Prime := by
  intro p hp; simp only [fp₃] at hp; fin_cases hp <;> norm_num

lemma wq₁_prime : ∀ p ∈ wq₁, p.Prime := by
  intro p hp; simp only [wq₁] at hp; fin_cases hp <;> norm_num

lemma wq₂_prime : ∀ p ∈ wq₂, p.Prime := by
  intro p hp; simp only [wq₂] at hp; fin_cases hp <;> norm_num

lemma wq₃_prime : ∀ p ∈ wq₃, p.Prime := by
  intro p hp; simp only [wq₃] at hp; fin_cases hp <;> norm_num

theorem factorPrimes_prime : ∀ p ∈ factorPrimes, p.Prime := by
  intro p hp
  simp only [factorPrimes, List.mem_append] at hp
  rcases hp with (h | h) | h
  exacts [fp₁_prime p h, fp₂_prime p h, fp₃_prime p h]

theorem witnessPrimesSq_prime : ∀ p ∈ witnessPrimesSq, p.Prime := by
  intro p hp
  simp only [witnessPrimesSq, List.mem_append] at hp
  rcases hp with (h | h) | h
  exacts [wq₁_prime p h, wq₂_prime p h, wq₃_prime p h]

theorem squareMembers_ok : ∀ e ∈ squareMembers, ¬ (3 : ℤ) ∣ e.1 ∧
    (9 - e.1 ^ 6).natAbs = e.2.prod ∧ ∀ r ∈ e.2, r ∈ factorPrimes ∧ r % 3 = 2 := by
  decide +kernel

theorem squareWitnesses_ok : ∀ e ∈ squareWitnesses, e.2 ∈ witnessPrimesSq ∧ e.2 % 3 = 1 ∧
    (e.2 : ℤ) ∣ 9 - e.1 ^ 6 := by
  decide +kernel

theorem square_coverage : ∀ n ∈ List.range 401, n % 3 ≠ 0 → n ≠ 0 →
    (n : ℤ) ∈ squareKs ∨ (n : ℤ) ∈ squareWitnesses.map Prod.fst := by
  decide +kernel

/-- The two lists partition the 267 values: `40 + 227`, no repetitions. -/
theorem square_partition : squareKs.length = 40 ∧ squareWitnesses.length = 227 ∧
    (squareKs ++ squareWitnesses.map Prod.fst).Nodup := by
  decide +kernel

/-- The new list contains the inert members and the single-split members. -/
theorem squareKs_contains : (∀ k ∈ inertMembers, k ∈ squareKs) ∧ (∀ k ∈ splitKs, k ∈ squareKs) ∧
    squareKs.filter (fun k => !(inertMembers.contains k || splitKs.contains k)) =
      [91, 151, 268, 271, 364] := by
  decide +kernel

theorem squareMembers_inertSq : ∀ e ∈ squareMembers, InertSq e.1 := by
  intro e he p hp hd
  obtain ⟨-, hN, hL⟩ := squareMembers_ok e he
  exact inert_of_factors e.2 (fun r hr => ⟨factorPrimes_prime r (hL r hr).1, (hL r hr).2⟩) hN hp hd

theorem noPoint_squareMembers {k : ℤ} (hk : k ∈ squareKs) :
    ¬ RectangleQuotient.PositivePoint 3 ((k : ℚ) ^ 3) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact family_three_square e.1 (squareMembers_ok e he).1 (squareMembers_inertSq e he)

theorem grid_squareMembers {k : ℤ} (hk : k ∈ squareKs) (hkpos : 0 < k)
    {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x) {i k' j l : Fin 3}
    (hik : i < k') (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k' j ^ 3 - x i j ^ 3) ≠ 3 / (k : ℚ) ^ 3 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k' j ^ 3 - x i j ^ 3) ≠ (k : ℚ) ^ 3 / 3 :=
  RectangleGapRatio.excluded (by norm_num) (pow_pos (by exact_mod_cast hkpos) 3)
    (noPoint_squareMembers hk) hx hik hjl

theorem minimal_squareMembers {k : ℤ} (hk : k ∈ squareKs) (hk2 : 2 ≤ k) :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 3 ((k : ℚ) ^ 3)) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 3 ((k : ℚ) ^ 3), ShapeTranslate.Realizable s :=
  minimal_of_noPoint hk2 (noPoint_squareMembers hk)

/-- **Completeness.** For `1 ≤ k ≤ 400`, `3 ∤ k`: `InertSq k ↔ k ∈ squareKs`. -/
theorem square_complete {k : ℤ} (h1 : 1 ≤ k) (h400 : k ≤ 400) (h3 : ¬ (3 : ℤ) ∣ k) :
    InertSq k ↔ k ∈ squareKs := by
  refine ⟨fun hI => ?_, fun hk => ?_⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k)
    rcases square_coverage n (List.mem_range.mpr (by omega)) (by omega) (by omega) with h | h
    · exact h
    · obtain ⟨e, he, he1⟩ := List.mem_map.mp h
      obtain ⟨hw, h31, hd⟩ := squareWitnesses_ok e he
      rw [he1] at hd
      have := hI e.2 (witnessPrimesSq_prime _ hw) hd
      omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact squareMembers_inertSq e he

/-! ## Why the residue test never helps at a prime of `9 − k⁶` -/

/-- If a prime `q` divides `9 − k⁶`, then `k³ ≡ ±3 (mod q)`, so 3 is a cube modulo `q`. -/
theorem cube_of_dvd {q : ℕ} (hq : q.Prime) {k : ℤ} (hd : (q : ℤ) ∣ 9 - k ^ 6) :
    ∃ y : ZMod q, y ^ 3 = 3 := by
  have := Fact.mk hq
  have h0 : ((9 - k ^ 6 : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
  push_cast at h0
  have h1 : ((k : ZMod q) ^ 3 - 3) * ((k : ZMod q) ^ 3 + 3) = 0 := by
    linear_combination -h0
  rcases mul_eq_zero.mp h1 with h | h
  · exact ⟨(k : ZMod q), by linear_combination h⟩
  · exact ⟨-(k : ZMod q), by linear_combination -h⟩

/-- On the 124 census primes of `RatioSplitCensus`: if `q = N(π)` divides some `9 − k⁶`, then
`π` fails `Test9`. -/
theorem test9_fails_of_dvd {e : ℕ × (ℤ × ℤ) × ℕ} (he : e ∈ cubicTable) {k : ℤ}
    (hd : (e.1 : ℤ) ∣ 9 - k ^ 6) : ¬ Test9 e.2.1 := by
  have hq := witnessPrimes_prime _ (cubicTable_ok e he).1
  exact fun ht => ((cubic_match e he).2.mp ht) (cube_of_dvd hq hd)

end OMA.SemiMagicCubes.RatioTwoSplit

#print axioms OMA.SemiMagicCubes.RatioTwoSplit.S1_square
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.S2_square
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.family_three_square
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.grid_three_square
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.minimal_three_square
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.no_positivePoint_3_753571
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.no_positivePoint_3_48228544
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.grid_3_753571
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.grid_3_48228544
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.minimal_0_3_753571
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.minimal_0_3_48228544
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.squareKs_eq
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.factorPrimes_prime
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.witnessPrimesSq_prime
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.squareMembers_ok
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.squareWitnesses_ok
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.square_coverage
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.square_partition
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.squareKs_contains
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.noPoint_squareMembers
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.grid_squareMembers
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.minimal_squareMembers
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.square_complete
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.cube_of_dvd
#print axioms OMA.SemiMagicCubes.RatioTwoSplit.test9_fails_of_dvd
