import RatioDescentFamily
import RectangleProperSubsets

/-!
# Beyond the inert family: a mod-9 test for one split prime

Continues `RatioDescentFamily` for the quotients `E(3, k³)` (`m = 3`, `n = k³`, `3 ∤ k`).

**Minimal rectangles.** `minimal_of_noPoint`: whenever `¬ PositivePoint 3 (k³)` and `k ≥ 2`, the
rectangle `0, 3, k³, k³ + 3` is a minimal non-realizable offset set
(`RectangleProperSubsets.minimal`). `inertMembers_cert` certifies, with explicit prime
factorizations, every `k ≤ 400` of the inert family: `k = 1, 2, 11, 17, 23, 41, 46, 80, 82,
173, 227, 257, 290, 293, 334, 382`. `grid_inertMembers` and `minimal_inertMembers` apply to all
of them. That this list is complete below 400 is a computation
([ratio_split_family_scan.log](ratio_split_family_scan.log)), not a Lean statement.

**One split prime.** Let `q = N(π)` be a split prime dividing `κ = 8k³(9 − k⁶)`.
* `class_split`: if every other prime of `κ` is 3 or `≡ 2 (mod 3)`, then
  `L₁ = s ζ^i ρ (√−3)^j γ³` with `ρ ∈ {1, π, π², π̄, π̄²}` (`rep`).
* `local9`: on `H : t³ − v³ − 6ntvw = 72nw³` with `3 ∤ n`, every primitive point has `3 ∣ w`,
  and `L₁/√−3 ≡ (rational unit) (mod 9)`; the `j = 0` alternative has the wrong `λ`-valuation.
* `Test9 π`: the explicit finite cubic-residue test. No class `ζ^i ρ ≠ 1` times a unit cube is
  `≡` a rational unit mod 9. It is decided by the kernel for each `π`.
* `family_three_cube_split`: these give `E(3, k³)(ℚ) = E[3]`.

Instances: `k = 7` (`q = 7`, ratio `3/343`) and `k = 13` (`q = 13`, ratio `3/2197`). In both
the split class is eliminated by `Test9`, so both lie genuinely outside the inert family. The test
fails for `π₆₁` (`k = 5`, where PARI gives rank 1), as it must.
-/

namespace OMA.SemiMagicCubes.RatioSplitFamily

open WeierstrassCurve RectangleQuotientRankDual RatioDescentFamily NumberField
open RatioThreeTripling (N_unit)

local notation "N" => padicNorm 3

/-! ## Minimal rectangles and the certified inert members -/

/-- A missing positive point on `E(3, k³)`, `k ≥ 2`, makes `0, 3, k³, k³ + 3` a minimal
non-realizable offset set. -/
theorem minimal_of_noPoint {k : ℤ} (hk2 : 2 ≤ k)
    (h : ¬ RectangleQuotient.PositivePoint 3 ((k : ℚ) ^ 3)) :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 3 ((k : ℚ) ^ 3)) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 3 ((k : ℚ) ^ 3), ShapeTranslate.Realizable s := by
  have hk8 : (8 : ℚ) ≤ (k : ℚ) ^ 3 := by
    have h2 : (2 : ℚ) ≤ k := by exact_mod_cast hk2
    have := pow_le_pow_left₀ (by norm_num) h2 3
    norm_num at this; exact this
  have hmin := RectangleProperSubsets.minimal (o := 0) (m := 3) (n := (k : ℚ) ^ 3) (L := 1)
    (by norm_num) (by linarith) (by norm_num) (by intro h'; linarith) (Or.inl h)
  simpa using hmin

/-- `k = 1`: the rectangle `0, 1, 3, 4` (ratio 3) is a minimal non-realizable offset set. -/
theorem minimal_0_1_3 :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 1 3) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 1 3, ShapeTranslate.Realizable s := by
  have hmin := RectangleProperSubsets.minimal (o := 0) (m := 1) (n := 3) (L := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr RatioThreeDescent.no_positivePoint)
  simpa using hmin

/-- The inert-family members `k ≤ 400`. -/
def inertMembers : List ℤ :=
  [1, 2, 11, 17, 23, 41, 46, 80, 82, 173, 227, 257, 290, 293, 334, 382]

/-- Kernel certificates: every listed `k` satisfies the hypothesis of
`RatioDescentFamily.family_three_cube`, by an explicit prime factorization of `k(9 − k⁶)`. -/
theorem inertMembers_cert : ∀ k ∈ inertMembers, ¬ (3 : ℤ) ∣ k ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k * (9 - k ^ 6) → p % 3 = 2 := by
  intro k hk
  simp only [inertMembers] at hk
  fin_cases hk <;> refine ⟨by decide, fun p hp hd => ?_⟩
  · exact inert_of_factors [2, 2, 2] (by intro q hq; fin_cases hq <;> norm_num)
      (by norm_num) hp hd
  · exact inert_of_factors [2, 5, 11] (by intro q hq; fin_cases hq <;> norm_num)
      (by norm_num) hp hd
  · exact inert_of_factors [2, 2, 2, 2, 2, 11, 23, 29, 83]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 2, 2, 5, 17, 491, 1229]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 2, 2, 5, 23, 1217, 3041]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 2, 2, 17, 41, 2027, 17231]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 11, 23, 131, 743, 8849]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 2, 2, 2, 5, 23, 113, 197, 511997]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 5, 41, 107, 5153, 110273]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 2, 2, 2, 5, 23, 173, 112559, 129443]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 2, 2, 2, 5, 227, 617, 9479, 292427]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 2, 2, 5, 257, 1697459, 4243649]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 5, 29, 71, 431, 797, 24389003]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 2, 2, 2, 2, 2, 5, 293, 1823, 6899, 157211]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 23, 167, 191, 195077, 1619987]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  · exact inert_of_factors [2, 5, 137, 191, 406883, 11148593]
      (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd

lemma inertMembers_pos : ∀ k ∈ inertMembers, 0 < k := by
  intro k hk; simp only [inertMembers] at hk; fin_cases hk <;> norm_num

/-- For every certified member, ratios `3/k³` and `k³/3` are impossible in every sorted grid. -/
theorem grid_inertMembers {k : ℤ} (hk : k ∈ inertMembers) {x : ResearchClaims.Grid ℚ}
    (hx : ResearchClaims.SortedRootGrid x) {i k' j l : Fin 3} (hik : i < k') (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k' j ^ 3 - x i j ^ 3) ≠ 3 / (k : ℚ) ^ 3 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k' j ^ 3 - x i j ^ 3) ≠ (k : ℚ) ^ 3 / 3 := by
  obtain ⟨h3, hin⟩ := inertMembers_cert k hk
  exact grid_three_cube k h3 (inertMembers_pos k hk) hin hx hik hjl

/-- For every certified member `k ≥ 2`, `0, 3, k³, k³ + 3` is a minimal non-realizable set. -/
theorem minimal_inertMembers {k : ℤ} (hk : k ∈ inertMembers) (hk2 : 2 ≤ k) :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 3 ((k : ℚ) ^ 3)) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 3 ((k : ℚ) ^ 3), ShapeTranslate.Realizable s := by
  obtain ⟨h3, hin⟩ := inertMembers_cert k hk
  exact minimal_of_noPoint hk2 (family_three_cube k h3 hin)

/-! ## Pair algebra -/

lemma zmul_assoc' (x y z : ℤ × ℤ) : zmul x (zmul y z) = zmul (zmul x y) z := by
  simp only [zmul, Prod.mk.injEq]; constructor <;> ring

lemma zmul_sqrt0 (e : ℤ × ℤ) : zmul e (sqrt3pow 0) = e := by
  simp only [zmul, sqrt3pow, Fin.val_zero, Nat.cast_zero, mul_zero]; ext <;> simp

lemma zmul_sqrt1 (e c : ℤ × ℤ) :
    zmul (zmul e (sqrt3pow 1)) c = ((zmul e c).1 - 2 * (zmul e c).2,
      2 * (zmul e c).1 - (zmul e c).2) := by
  simp only [zmul, sqrt3pow, Fin.val_one, Nat.cast_one, mul_one, Prod.mk.injEq]
  constructor <;> ring

lemma znorm_zconj (x : ℤ × ℤ) : znorm (zconj x) = znorm x := by
  simp only [znorm, zconj]; ring

/-! ## Arithmetic modulo 9 -/

def cast9 (p : ℤ × ℤ) : ZMod 9 × ZMod 9 := ((p.1 : ZMod 9), (p.2 : ZMod 9))

def pmul (x y : ZMod 9 × ZMod 9) : ZMod 9 × ZMod 9 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def pcube (x : ZMod 9 × ZMod 9) : ZMod 9 × ZMod 9 := pmul x (pmul x x)

lemma cast9_zmul (x y : ℤ × ℤ) : cast9 (zmul x y) = pmul (cast9 x) (cast9 y) := by
  simp only [cast9, zmul, pmul, Int.cast_sub, Int.cast_mul, Int.cast_add]

lemma cast9_zcube (x : ℤ × ℤ) : cast9 (zcube x) = pcube (cast9 x) := by
  simp only [zcube, pcube, cast9_zmul]

/-- **The mod-9 test for a split prime.** For `ρ` among `1, π, π², π̄, π̄²` and a unit `ζ^i`,
no product with a cube is `≡ (rational unit)·√−3 (mod 3)` (the `j = 0` alternative), and only
the trivial class is `≡` a rational unit mod 9 (the `j = 1` alternative). -/
def Test9 (x : ℤ × ℤ) : Prop :=
  ∀ (i : Fin 3) (a : Fin 5) (A B : ZMod 9),
    (3 * (pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube (A, B))).1 ≠ 0 →
      3 * ((pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube (A, B))).2 -
        2 * (pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube (A, B))).1) ≠ 0) ∧
    (3 * (pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube (A, B))).1 ≠ 0 →
      (pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube (A, B))).2 = 0 → i = 0 ∧ a = 0)

lemma cancel9 : ∀ S X Y : ZMod 9, 3 * (S * X) ≠ 0 → S * Y = 0 → 3 * X ≠ 0 ∧ Y = 0 := by
  decide

lemma cancel9' : ∀ S X Y : ZMod 9, 3 * (S * X) ≠ 0 → 3 * (S * Y - 2 * (S * X)) = 0 →
    3 * X ≠ 0 ∧ 3 * (Y - 2 * X) = 0 := by
  decide

lemma three_mul_ne {x : ℤ} (h : ¬ (3 : ℤ) ∣ x) : 3 * (x : ZMod 9) ≠ 0 := by
  intro h0
  have h9 : ((3 * x : ℤ) : ZMod 9) = 0 := by push_cast; exact h0
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp h9
  exact h ⟨c, by push_cast at hc; omega⟩

lemma cast9_zero {x : ℤ} (h : (9 : ℤ) ∣ x) : (x : ZMod 9) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x 9).mpr (by exact_mod_cast h)

/-! ## The 3-adic condition modulo 9 -/

open RatioThreeDescent (three_dvd_of_sq cast_ne_zero_of_not_dvd) in
/-- **`local9`.** On `H : t³ − v³ − 6ntvw = 72nw³` with `3 ∤ n`, a primitive point with
`L₁ = s·e·(√−3)^j·γ³` gives, for `Q = e·γ³`: either `j = 0` with `sQ ≡ (c, 2c) (mod 3)`, or
`j = 1` with `sQ ≡ (c, 0) (mod 9)`, `3 ∤ c`. -/
theorem local9 {n t v w s : ℤ} {e γ : ℤ × ℤ} {j : Fin 2} (hn3 : ¬ (3 : ℤ) ∣ n)
    (hprim : Primitive t v w) (hH : OnH n (36 * n) t v w)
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
      generalize (n : ZMod 3) = Nn
      revert T V W Nn; decide
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
  have ht : t = v + 3 * m := by linarith
  -- `3 ∤ w` is impossible
  have hw3 : (3 : ℤ) ∣ w := by
    by_contra hw3
    have hv3 : (3 : ℤ) ∣ v := by
      have e3 : 3 * (2 * n * v ^ 2 * w) =
          3 * (3 * (m * v ^ 2 + 3 * m ^ 2 * v + 3 * m ^ 3 - 2 * n * m * v * w -
            2 * (4 * n) * w ^ 3)) := by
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
    have e27 : 9 * (3 * (t₁ ^ 3 - v₁ ^ 3 - 2 * n * t₁ * v₁ * w)) = 9 * (8 * n * w ^ 3) := by
      rw [ht₁, hv₁] at hH; linear_combination hH
    have e := mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) e27
    have hd : (3 : ℤ) ∣ 8 * n * w ^ 3 := ⟨_, e.symm⟩
    rcases Int.prime_three.dvd_or_dvd hd with h | h
    · rcases Int.prime_three.dvd_or_dvd h with h | h
      · exact absurd h (by decide)
      · exact hn3 h
    · exact hw3 (Int.prime_three.dvd_of_dvd_pow h)
  obtain ⟨w', hw'⟩ := hw3
  have hv3 : ¬ (3 : ℤ) ∣ v := fun hv =>
    hp3 ⟨by rw [ht]; exact dvd_add hv (dvd_mul_right 3 m), hv, ⟨w', hw'⟩⟩
  obtain ⟨n', hn'⟩ : (3 : ℤ) ∣ m - 2 * n * w' := by
    have e9 : 9 * (v ^ 2 * (m - 2 * n * w') + 3 * (m ^ 2 * v + m ^ 3 - 2 * n * m * v * w' -
        2 * (36 * n) * w' ^ 3)) = 9 * 0 := by
      rw [ht, hw'] at hH; linear_combination hH
    have e := mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) e9
    have hd : (3 : ℤ) ∣ v ^ 2 * (m - 2 * n * w') :=
      ⟨-(m ^ 2 * v + m ^ 3 - 2 * n * m * v * w' - 2 * (36 * n) * w' ^ 3), by
        linear_combination e⟩
    rcases Int.prime_three.dvd_or_dvd hd with h | h
    · exact absurd (three_dvd_of_sq h) hv3
    · exact h
  -- the next digit: `n' ≡ n w' (mod 3)`
  obtain ⟨n'', hn''⟩ : (3 : ℤ) ∣ n' - n * w' := by
    have e27 : 27 * (v ^ 2 * n' + m ^ 2 * v + m ^ 3 - 2 * n * m * v * w' - 72 * n * w' ^ 3) =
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
      generalize (n' : ZMod 3) = P; generalize (m : ZMod 3) = M
      revert V W Nn P M; decide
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

/-! ## The φ-class with one split prime -/

section Eisenstein

open RectangleQuotientRankFactorization

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

include hζ in
/-- **The φ-class when `κ` has one split prime `q = N(π)`** (all others `3` or `≡ 2 (mod 3)`):
`L₁ = s ζ^i ρ (√−3)^j γ³` with `ρ ∈ {1, π, π², π̄, π̄²}`. -/
theorem class_split_aux {n b t v w : ℤ} (hprim : Primitive t v w) (hH : OnH n b t v w)
    (hw : w ≠ 0) (hκ0 : 2 * b - 8 * n ^ 3 ≠ 0) (x : ℤ × ℤ) (hq : (znorm x).natAbs.Prime)
    (hsplit : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * b - 8 * n ^ 3 →
      p = 3 ∨ p % 3 = 2 ∨ (p : ℤ) = znorm x) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (i : Fin 3) (a : Fin 5) (j : Fin 2),
      L1 n t v w = zsmul s (zmul (zmul (zpowζ i) (zmul (rep x a) (sqrt3pow j))) (zcube γ)) := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℤ, κ = 2 * b - 8 * n ^ 3 := ⟨_, rfl⟩
  rw [← hκdef] at hκ0 hsplit
  have hprod := prod_eq hζ hH
  rw [← hκdef] at hprod
  have hprod' := hprod
  simp only [RatioDescentFamily.ev_L1] at hprod'
  set X := ev (η : 𝓞 K) (L1 n t v w) with hXdef
  set Y := ev ((η : 𝓞 K) ^ 2) (L1 n t v w) with hYdef
  set A : 𝓞 K := (t : 𝓞 K) - v - 2 * n * w with hAdef
  have hW0 : (w : 𝓞 K) ≠ 0 := by exact_mod_cast hw
  have hκK : (κ : 𝓞 K) ≠ 0 := by exact_mod_cast hκ0
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hprod
    exact mul_ne_zero hκK (pow_ne_zero 3 hW0) hprod.symm
  set S := κ.natAbs.primeFactors.filter (fun p : ℕ => p ≠ 3 ∧ (p : ℤ) ≠ znorm x) with hSdef
  have hS : ∀ p ∈ S, Irreducible (p : 𝓞 K) := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpd, -⟩, hp3, hpq⟩ := hp
    have hpd' : (p : ℤ) ∣ κ := Int.natCast_dvd.mpr hpd
    rcases hsplit p hpp hpd' with h | h | h
    · exact absurd h hp3
    · exact irreducible_inert hζ hpp (by exact_mod_cast h)
    · exact absurd h hpq
  obtain ⟨r, G₁, hXG, hG₁, hnd, hcop⟩ := strip S hS hX0
  have iπ : Irreducible (ev (η : 𝓞 K) x) := irreducible_of_znorm hζ hq
  have iπ' : Irreducible (ev (η : 𝓞 K) (zconj x)) :=
    irreducible_of_znorm hζ (by rwa [znorm_zconj])
  obtain ⟨a₁, G₂, h₂, e₂⟩ := WfDvdMonoid.max_power_factor' hG₁ iπ.not_isUnit
  have hG₂ : G₂ ≠ 0 := by rintro rfl; exact hG₁ (by rw [e₂, mul_zero])
  obtain ⟨a₂, G₃, h₃, e₃⟩ := WfDvdMonoid.max_power_factor' hG₂ iπ'.not_isUnit
  have hG₃ : G₃ ≠ 0 := by rintro rfl; exact hG₂ (by rw [e₃, mul_zero])
  have il := lam_irreducible hζ
  obtain ⟨e, G, he, hG₃e⟩ := WfDvdMonoid.max_power_factor' hG₃ il.not_isUnit
  have hG : G ≠ 0 := by rintro rfl; exact hG₃ (by rw [hG₃e, mul_zero])
  have c3 : G ∣ G₃ := Dvd.intro_left _ hG₃e.symm
  have c2 : G ∣ G₂ := c3.trans (Dvd.intro_left _ e₃.symm)
  have c1 : G ∣ G₁ := c2.trans (Dvd.intro_left _ e₂.symm)
  have hGX : G ∣ X := c1.trans (Dvd.intro_left _ hXG.symm)
  have hu3 : IsUnit (-((η : 𝓞 K) ^ 2)) :=
    IsUnit.of_mul_eq_one (-(η : 𝓞 K)) (by linear_combination eta_cube hζ)
  have no3 : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ 3 := fun z hz hzG h => by
    rw [RatioThreeDescent.three_eq_lam hζ] at h
    rcases hz.dvd_or_dvd h with h | h
    · exact hz.not_isUnit (isUnit_of_dvd_unit h hu3)
    · exact he ((hz.irreducible.associated_of_dvd il (hz.dvd_of_dvd_pow h)).symm.dvd.trans hzG)
  have noκ : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ (κ : 𝓞 K) := fun z hz hzG h => by
    obtain ⟨q, hq', hzq⟩ := prime_dvd_int hκ0 hz h
    by_cases hq3 : q = 3
    · subst hq3; exact no3 z hz hzG (by simpa using hzq)
    by_cases hqx : (q : ℤ) = znorm x
    · have hzq' : z ∣ ev (η : 𝓞 K) x * ev η (zconj x) := by
        rw [ev_mul_conj hζ, ← hqx]; simpa using hzq
      rcases hz.dvd_or_dvd hzq' with h' | h'
      · exact h₂ ((hz.irreducible.associated_of_dvd iπ h').symm.dvd.trans (hzG.trans c2))
      · exact h₃ ((hz.irreducible.associated_of_dvd iπ' h').symm.dvd.trans (hzG.trans c3))
    · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hq', hq3, hqx⟩
      exact hnd q hqS ((hz.irreducible.associated_of_dvd (hS q hqS) hzq).symm.dvd.trans
        (hzG.trans c1))
  obtain ⟨a, b', c, habc⟩ := RectangleQuotientRankFactorization.primitive_bezout hprim
  have hbez : ∃ a b c : 𝓞 K, a * t + b * v + c * w = 1 := ⟨a, b', c, by exact_mod_cast habc⟩
  have cA : IsCoprime G A := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzA => by
    obtain ⟨n1, -⟩ := support hζ hz (noκ z hz hzG) (no3 z hz hzG) hprod' hbez
    exact n1 ⟨by rw [← RatioDescentFamily.ev_L1]; exact hzG.trans hGX, hzA⟩
  have cY : IsCoprime G Y := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzY => by
    obtain ⟨-, n2⟩ := support hζ hz (noκ z hz hzG) (no3 z hz hzG) hprod' hbez
    exact n2 ⟨by rw [← RatioDescentFamily.ev_L1]; exact hzG.trans hGX, by rw [← RatioDescentFamily.ev_L1]; exact hzY⟩
  have cr : IsCoprime G (r : 𝓞 K) := hcop.of_isCoprime_of_dvd_left c1
  have cπ : IsCoprime G (ev (η : 𝓞 K) x ^ a₁) :=
    iπ.coprime_pow_of_not_dvd a₁ (fun h => h₂ (h.trans c2))
  have cπ' : IsCoprime G (ev (η : 𝓞 K) (zconj x) ^ a₂) :=
    iπ'.coprime_pow_of_not_dvd a₂ (fun h => h₃ (h.trans c3))
  have cl : IsCoprime G (((η : 𝓞 K) - 1) ^ e) := il.coprime_pow_of_not_dvd e he
  have cκ : IsCoprime G ((κ : 𝓞 K) ^ 2) :=
    IsCoprime.pow_right (isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzk =>
      noκ z hz hzG hzk)
  have hXB : X = ((r : 𝓞 K) * ev (η : 𝓞 K) x ^ a₁ * ev η (zconj x) ^ a₂ *
      ((η : 𝓞 K) - 1) ^ e) * G := by
    rw [hXG, e₂, e₃, hG₃e]; ring
  have hcube : G * (A * Y * ((r : 𝓞 K) * ev (η : 𝓞 K) x ^ a₁ * ev η (zconj x) ^ a₂ *
      ((η : 𝓞 K) - 1) ^ e) * (κ : 𝓞 K) ^ 2) = ((κ : 𝓞 K) * w) ^ 3 := by
    rw [hXB] at hprod
    linear_combination (κ : 𝓞 K) ^ 2 * hprod
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow'
    (((cA.mul_right cY).mul_right (((cr.mul_right cπ).mul_right cπ').mul_right cl)).mul_right
      cκ) hcube
  obtain ⟨mq, idx, g, hsp⟩ := split_pow hζ x a₁ a₂
  obtain ⟨sl, kl, j, gl, hl⟩ := lam_pow hζ e
  obtain ⟨su, ku, hu⟩ := unit_form hζ u
  obtain ⟨γ, hγ⟩ := ev_surj hζ (g * gl * d)
  refine ⟨r * znorm x ^ mq * sl * su, γ, ⟨(kl + ku) % 3, Nat.mod_lt _ (by norm_num)⟩, idx, j,
    ev_inj hζ ?_⟩
  have hk : (η : 𝓞 K) ^ ((kl + ku) % 3) = η ^ kl * η ^ ku := by
    rw [← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (kl + ku) 3, pow_add, pow_mul, eta_cube hζ, one_pow,
      mul_one]
  rw [ev_zsmul, ev_zmul (eta_rel hζ), ev_zmul (eta_rel hζ), ev_zmul (eta_rel hζ),
    ev_zcube (eta_rel hζ), hγ, ev_zpowζ hζ, ← hXdef, hXB, ← hd, hl, hu]
  rw [hk]
  push_cast
  linear_combination ((r : 𝓞 K) * sl * su * η ^ kl * η ^ ku * ev (η : 𝓞 K) (sqrt3pow j) *
    gl ^ 3 * d ^ 3) * hsp

end Eisenstein

set_option backward.isDefEq.respectTransparency false in
theorem class_split {n b t v w : ℤ} (hprim : Primitive t v w) (hH : OnH n b t v w)
    (hw : w ≠ 0) (hκ0 : 2 * b - 8 * n ^ 3 ≠ 0) (x : ℤ × ℤ) (hq : (znorm x).natAbs.Prime)
    (hsplit : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * b - 8 * n ^ 3 →
      p = 3 ∨ p % 3 = 2 ∨ (p : ℤ) = znorm x) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (i : Fin 3) (a : Fin 5) (j : Fin 2),
      L1 n t v w = zsmul s (zmul (zmul (zpowζ i) (zmul (rep x a) (sqrt3pow j))) (zcube γ)) :=
  class_split_aux (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hprim hH hw hκ0
    x hq hsplit

/-! ## The family with one split prime -/

/-- **(S2) with one split prime.** The class of `class_split`, the 3-adic condition `local9`
and the finite test `Test9 π` leave only the trivial class. -/
theorem S2_split (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k) (x : ℤ × ℤ) (hq : (znorm x).natAbs.Prime)
    (hsplit : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k * (9 - k ^ 6) → p % 3 = 2 ∨ (p : ℤ) = znorm x)
    (htest : Test9 x) : S2 (k ^ 3) (36 * k ^ 3) := by
  intro t v w hprim hH hw
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero 3)
  have hk6 : k ^ 6 ≠ 9 := fun h =>
    hk (Int.prime_three.dvd_of_dvd_pow (n := 6) ⟨3, by rw [h]; norm_num⟩)
  have hκ0 : 2 * (36 * k ^ 3) - 8 * (k ^ 3) ^ 3 ≠ 0 := by
    rw [kappa_cube]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk0))
      (mul_ne_zero hk0 (by intro h; apply hk6; linarith))
  have hin : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * (36 * k ^ 3) - 8 * (k ^ 3) ^ 3 →
      p = 3 ∨ p % 3 = 2 ∨ (p : ℤ) = znorm x := by
    intro p hp hd
    rw [kappa_cube] at hd
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    right
    rcases hpz.dvd_or_dvd hd with h | h
    · rcases hpz.dvd_or_dvd h with h | h
      · left
        have : p ∣ 8 := by exact_mod_cast h
        have h2 : p ∣ 2 ^ 3 := by simpa using this
        rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)]
      · exact hsplit p hp (dvd_mul_of_dvd_left (hpz.dvd_of_dvd_pow h) _)
    · exact hsplit p hp h
  obtain ⟨s, γ, i, a, j, hdec⟩ := class_split hprim hH hw hκ0 x hq hin
  rw [zmul_assoc'] at hdec
  have hn3 : ¬ (3 : ℤ) ∣ k ^ 3 := fun h => hk (Int.prime_three.dvd_of_dvd_pow h)
  have hH' : OnH (k ^ 3) (36 * k ^ 3) t v w := hH
  have hloc := local9 (e := zmul (zpowζ i) (rep x a)) hn3 hprim hH' hdec
  have hγ9 : cast9 γ = ((γ.1 : ZMod 9), (γ.2 : ZMod 9)) := rfl
  have hc : cast9 (zmul (zmul (zpowζ i) (rep x a)) (zcube γ)) =
      pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9))) := by
    rw [cast9_zmul, cast9_zcube, hγ9]
  have hc1 : (((zmul (zmul (zpowζ i) (rep x a)) (zcube γ)).1 : ℤ) : ZMod 9) =
      (pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9)))).1 :=
    congrArg Prod.fst hc
  have hc2 : (((zmul (zmul (zpowζ i) (rep x a)) (zcube γ)).2 : ℤ) : ZMod 9) =
      (pmul (cast9 (zmul (zpowζ i) (rep x a))) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9)))).2 :=
    congrArg Prod.snd hc
  have ht := htest i a (γ.1 : ZMod 9) (γ.2 : ZMod 9)
  rcases hloc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    push_cast at h1 h2
    rw [hc1] at h1 h2
    rw [hc2] at h2
    obtain ⟨h1', h2'⟩ := cancel9' _ _ _ h1 h2
    exact ht.1 h1' h2'
  · push_cast at h1 h2
    rw [hc1] at h1
    rw [hc2] at h2
    obtain ⟨h1', h2'⟩ := cancel9 _ _ _ h1 h2
    obtain ⟨rfl, rfl⟩ := ht.2 h1' h2'
    refine ⟨s, γ, j, ?_⟩
    have e0 : zmul (zpowζ 0) (rep x 0) = (1, 0) := by
      simp [zpowζ, rep, zmul]
    have e1 : zmul ((1 : ℤ), (0 : ℤ)) (sqrt3pow j) = sqrt3pow j := by
      simp only [zmul]; ext <;> simp
    rw [hdec, e0, e1]

/-- The 3-adic and discriminant side conditions of `RatioDescentFamily` for `n = k³`, `b = 36k³`. -/
lemma cube_setup (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k) :
    N ((3 * ((k ^ 3 : ℤ) : ℚ)) / 3) ≤ 1 ∧ N (((36 * k ^ 3 : ℤ) : ℚ) / 9) = 1 ∧
      (Wab (3 * ((k ^ 3 : ℤ) : ℚ)) ((36 * k ^ 3 : ℤ) : ℚ)).Δ ≠ 0 := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero 3)
  have hk6 : k ^ 6 ≠ 9 := fun h =>
    hk (Int.prime_three.dvd_of_dvd_pow (n := 6) ⟨3, by rw [h]; norm_num⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [show (3 * ((k ^ 3 : ℤ) : ℚ)) / 3 = ((k ^ 3 : ℤ) : ℚ) by ring]
    exact padicNorm.of_int _
  · rw [show ((36 * k ^ 3 : ℤ) : ℚ) / 9 = ((4 * k ^ 3 : ℤ) : ℚ) by push_cast; ring]
    apply N_unit (4 * k ^ 3) _ rfl
    intro h
    rcases Int.prime_three.dvd_or_dvd h with h | h
    · exact absurd h (by decide)
    · exact hk (Int.prime_three.dvd_of_dvd_pow h)
  · rw [disc_eq]
    have : (16 * ((36 * k ^ 3 : ℤ) : ℚ) ^ 3 *
        (4 * (3 * ((k ^ 3 : ℤ) : ℚ)) ^ 3 - 27 * ((36 * k ^ 3 : ℤ) : ℚ))) =
        ((16 * (36 * k ^ 3) ^ 3 * (108 * k ^ 3 * (k ^ 6 - 9)) : ℤ) : ℚ) := by push_cast; ring
    rw [this]
    have h69 : k ^ 6 - 9 ≠ 0 := sub_ne_zero.mpr hk6
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (mul_ne_zero
      (by norm_num) (pow_ne_zero 3 hk0)))) (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 3 hk0)) h69)

/-- **Family theorem with one split prime.** Suppose `3 ∤ k`, every prime factor of `k(9 − k⁶)`
is `≡ 2 (mod 3)` or equals `q = N(π)` (prime), and `π` passes `Test9`. Then `E(3, k³)` has no
rational point with `X > 0`. -/
theorem family_three_cube_split (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k) (x : ℤ × ℤ)
    (hq : (znorm x).natAbs.Prime)
    (hsplit : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k * (9 - k ^ 6) → p % 3 = 2 ∨ (p : ℤ) = znorm x)
    (htest : Test9 x) : ¬ RectangleQuotient.PositivePoint 3 ((k : ℚ) ^ 3) := by
  obtain ⟨hα, hβ, hΔ⟩ := cube_setup k hk
  unfold RectangleQuotient.PositivePoint
  rintro ⟨X, Y, hX, hXY⟩
  have hXY' : Y ^ 2 = f (3 * ((k ^ 3 : ℤ) : ℚ)) ((36 * k ^ 3 : ℤ) : ℚ) X := by
    simp only [f]; push_cast; linear_combination hXY
  exact hX.ne' (no_point hα hβ hΔ (S1_cube k hk) (S2_split k hk x hq hsplit htest) hXY')

/-- Prime factors of `M` from an explicit factorization into primes `≡ 2 (mod 3)` or `= q`. -/
lemma split_of_factors {M : ℤ} {q : ℤ} (L : List ℕ)
    (hL : ∀ r ∈ L, r.Prime ∧ (r % 3 = 2 ∨ (r : ℤ) = q))
    (hN : M.natAbs = L.prod) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ M) :
    p % 3 = 2 ∨ (p : ℤ) = q := by
  have hpd : p ∣ L.prod := by
    rw [← hN]; have := Int.natAbs_dvd_natAbs.mpr hd; simpa using this
  obtain ⟨r, hr, hpr⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp hpd
  rw [(Nat.prime_dvd_prime_iff_eq hp (hL r hr).1).mp hpr]
  exact (hL r hr).2

/-! ## Instances beyond the inert family -/

/-- `π₇ = 3 + ζ` passes the mod-9 test. -/
theorem test9_7 : Test9 (3, 1) := by unfold Test9; decide +kernel

/-- `π₁₃ = 4 + ζ` passes the mod-9 test. -/
theorem test9_13 : Test9 (4, 1) := by unfold Test9; decide +kernel

/-- **`k = 7`: ratio `3/343`.** `7(9 − 7⁶) = −2³·5·7·17·173`, with the split prime `7 = N(3 + ζ)`
eliminated by `Test9`. -/
theorem no_positivePoint_3_343 : ¬ RectangleQuotient.PositivePoint 3 343 := by
  have h := family_three_cube_split 7 (by decide) (3, 1) (by norm_num [znorm])
    (fun p hp hd => split_of_factors [2, 2, 2, 5, 7, 17, 173]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd) test9_7
  norm_num at h
  exact h

/-- **`k = 13`: ratio `3/2197`.** `13(9 − 13⁶) = −2⁴·5²·11·13·1097`, with the split prime
`13 = N(4 + ζ)` eliminated by `Test9`. -/
theorem no_positivePoint_3_2197 : ¬ RectangleQuotient.PositivePoint 3 2197 := by
  have h := family_three_cube_split 13 (by decide) (4, 1) (by norm_num [znorm])
    (fun p hp hd => split_of_factors [2, 2, 2, 2, 5, 5, 11, 13, 1097]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd) test9_13
  norm_num at h
  exact h

/-- Ratios `3/343` and `343/3` are impossible in every sorted rational cube grid. -/
theorem grid_3_343 {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 3 / 343 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 343 / 3 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) no_positivePoint_3_343 hx hik hjl

/-- Ratios `3/2197` and `2197/3` are impossible in every sorted rational cube grid. -/
theorem grid_3_2197 {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 3 / 2197 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 2197 / 3 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) no_positivePoint_3_2197 hx hik hjl

/-- `0, 3, 343, 346` is a minimal non-realizable offset set. -/
theorem minimal_0_3_343 :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 3 343) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 3 343, ShapeTranslate.Realizable s := by
  have h := minimal_of_noPoint (k := 7) (by norm_num) (by norm_num; exact no_positivePoint_3_343)
  norm_num at h
  exact h

/-- `0, 3, 2197, 2200` is a minimal non-realizable offset set. -/
theorem minimal_0_3_2197 :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 3 2197) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 3 2197, ShapeTranslate.Realizable s := by
  have h := minimal_of_noPoint (k := 13) (by norm_num) (by norm_num; exact no_positivePoint_3_2197)
  norm_num at h
  exact h

end OMA.SemiMagicCubes.RatioSplitFamily

#print axioms OMA.SemiMagicCubes.RatioSplitFamily.minimal_of_noPoint
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.minimal_0_1_3
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.inertMembers_cert
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.grid_inertMembers
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.minimal_inertMembers
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.local9
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.class_split
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.S2_split
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.family_three_cube_split
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.test9_7
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.test9_13
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.no_positivePoint_3_343
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.no_positivePoint_3_2197
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.grid_3_343
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.grid_3_2197
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.minimal_0_3_343
#print axioms OMA.SemiMagicCubes.RatioSplitFamily.minimal_0_3_2197
