import AllGapDeterminant
import RootHeightCredit

/-!
# The residual `Δ / M`

For a sorted integer root grid `g` with gap product `Δ` and credited divisor
`M = creditProduct g` (`AllGapDeterminant`), the residual is

    residual g = ∏_{p ∣ Δ, p ≠ 3} p ^ (v_p(Δ) − primeCredit p g) · 3 ^ (v₃(Δ) − threeCredit g).

* `gapProduct_eq`: `Δ = M · residual g`, so `M ∣ Δ` and `residual g = Δ / M` is a positive
  integer.
* The residual exponents:
  - at a prime `p ≠ 3` prime to all roots, the gap valuations of the incompatible pairs
    (`residual_exp_unit`); zero at `p ≡ 2 (mod 3)` (`inert_residual_exp`), where every
    colliding pair is compatible (`inert_compat`);
  - at a prime dividing a root, all of `v_p(Δ)` (`residual_exp_nonunit`, `residual_exp_three_nonunit`);
  - at `3` with all roots prime to `3`, the number of the six gaps divisible by `3`
    (`residual_exp_three`), at most `6`.
* Lower bounds: `26244 · a¹⁵ ≤ 62 · gcd(36, M) · residual g` and `729 · a¹⁵ ≤ 62 · residual g`
  (`a = g 0 0`) from the lcm bound, and `5 · 10²⁵ < residual g` from
  `RootHeightCredit.uniform_residual_bound`.
* The compatible branch: if every prime of `Δ` is prime to all nine roots
  (`RootsPrimeToGaps`) and every colliding pair at every split prime of `Δ` is compatible
  (`SplitCompatible`), then `residual g = 3 ^ e` with `e ≤ 6` and `Δ ≤ 729 · M`
  (`branch_bound`); with the height bound no sorted grid lies on this branch
  (`branch_excluded`).  For all roots prime to `3`, the part of the residual away from `3`
  exceeds `5 · 10²⁵ / 729` (`awayResidual_lower`).
-/

namespace OMA.SemiMagicCubes.ResidualGapProduct

open ResearchClaims SplitGap AllGapDeterminant
open scoped Matrix

-- The gap product and its valuations

theorem gap_pos {g : Grid ℤ} (hg : SortedRootGrid g) (s : Fin 3) :
    0 < SixGaps.gap g s ∧ 0 < SixGaps.gap (SixGaps.transpose g) s := by
  have ordered : (indexPair s).1 < (indexPair s).2 := by fin_cases s <;> decide
  exact ⟨sub_pos.mpr (Odd.strictMono_pow (by decide : Odd 3) (hg.2.2.2.1 0 ordered)),
    sub_pos.mpr (Odd.strictMono_pow (by decide : Odd 3) (hg.2.2.1 0 ordered))⟩

theorem gapProduct_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < SixGaps.gapProduct g :=
  mul_pos (Finset.prod_pos fun s _ => (gap_pos hg s).1)
    (Finset.prod_pos fun s _ => (gap_pos hg s).2)

theorem val_gapProduct {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] :
    padicValInt p (SixGaps.gapProduct g) =
      (∑ s, padicValInt p (SixGaps.gap g s)) +
        ∑ s, padicValInt p (SixGaps.gap (SixGaps.transpose g) s) := by
  have three {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
      padicValInt p (a * b * c) = padicValInt p a + padicValInt p b + padicValInt p c := by
    rw [padicValInt.mul (mul_ne_zero ha hb) hc, padicValInt.mul ha hb]
  have r (s : Fin 3) := (gap_pos hg s).1.ne'
  have c (s : Fin 3) := (gap_pos hg s).2.ne'
  unfold SixGaps.gapProduct
  rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    padicValInt.mul (mul_ne_zero (mul_ne_zero (r 0) (r 1)) (r 2))
      (mul_ne_zero (mul_ne_zero (c 0) (c 1)) (c 2)),
    three (r 0) (r 1) (r 2), three (c 0) (c 1) (c 2)]

theorem rows_sum (p : ℕ) (g : Grid ℤ) :
    ∑ s, padicValInt p (SixGaps.gap g s) =
      padicValInt p (Matrix.of g 1 0 ^ 3 - Matrix.of g 0 0 ^ 3) +
        padicValInt p (Matrix.of g 2 0 ^ 3 - Matrix.of g 0 0 ^ 3) +
        padicValInt p (Matrix.of g 2 0 ^ 3 - Matrix.of g 1 0 ^ 3) :=
  Fin.sum_univ_three _

theorem cols_sum (p : ℕ) (g : Grid ℤ) :
    ∑ s, padicValInt p (SixGaps.gap (SixGaps.transpose g) s) =
      padicValInt p ((Matrix.of g)ᵀ 1 0 ^ 3 - (Matrix.of g)ᵀ 0 0 ^ 3) +
        padicValInt p ((Matrix.of g)ᵀ 2 0 ^ 3 - (Matrix.of g)ᵀ 0 0 ^ 3) +
        padicValInt p ((Matrix.of g)ᵀ 2 0 ^ 3 - (Matrix.of g)ᵀ 1 0 ^ 3) :=
  Fin.sum_univ_three _

open Classical in
/-- The gap valuations of the row pairs that are not compatible at `p`. -/
noncomputable def missed (p : ℕ) (X : Matrix (Fin 3) (Fin 3) ℤ) : ℕ :=
  (if RowCompat p X 0 1 then 0 else padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3)) +
  (if RowCompat p X 0 2 then 0 else padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3)) +
  (if RowCompat p X 1 2 then 0 else padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3))

theorem credit_add_missed (p : ℕ) (X : Matrix (Fin 3) (Fin 3) ℤ) :
    rowCredit p X + missed p X = padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) := by
  unfold rowCredit missed
  split_ifs <;> omega

theorem primeCredit_le {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] :
    primeCredit p g ≤ padicValInt p (SixGaps.gapProduct g) := by
  have h1 := credit_add_missed p (Matrix.of g)
  have h2 := credit_add_missed p (Matrix.of g)ᵀ
  rw [val_gapProduct hg, rows_sum, cols_sum]
  unfold primeCredit colCredit
  split_ifs <;> omega

theorem threeCredit_le {g : Grid ℤ} (hg : SortedRootGrid g) :
    threeCredit g ≤ padicValInt 3 (SixGaps.gapProduct g) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [val_gapProduct hg]
  unfold threeCredit
  split_ifs
  · simp only [Fin.sum_univ_three]
    omega
  · exact Nat.zero_le _

-- The factorization `Δ = M · residual`

/-- Any positive integer splits along exponents bounded by its valuations. -/
theorem factor_split {n : ℤ} (hn : 0 < n) (e : ℕ → ℕ) (e3 : ℕ)
    (he : ∀ p ∈ n.natAbs.primeFactors.erase 3, e p ≤ padicValInt p n)
    (he3 : e3 ≤ padicValInt 3 n) :
    n = ((∏ p ∈ n.natAbs.primeFactors.erase 3, (p : ℤ) ^ e p) * 3 ^ e3) *
      ((∏ p ∈ n.natAbs.primeFactors.erase 3, (p : ℤ) ^ (padicValInt p n - e p)) *
        3 ^ (padicValInt 3 n - e3)) := by
  have hn0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn.ne'
  have fac : n = ∏ p ∈ n.natAbs.primeFactors, (p : ℤ) ^ padicValInt p n := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) (Nat.prod_primeFactors_pow_factorization hn0)
    simp only [Nat.cast_prod, Nat.cast_pow, Int.natAbs_of_nonneg hn.le] at h
    refine h.trans (Finset.prod_congr rfl fun p hp => ?_)
    exact congrArg ((p : ℤ) ^ ·) (Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp))
  have split : ∏ p ∈ n.natAbs.primeFactors, (p : ℤ) ^ padicValInt p n =
      (∏ p ∈ n.natAbs.primeFactors.erase 3, (p : ℤ) ^ padicValInt p n) * 3 ^ padicValInt 3 n := by
    by_cases h3 : 3 ∈ n.natAbs.primeFactors
    · exact (Finset.prod_erase_mul _ _ h3).symm
    · have v0 : padicValInt 3 n = 0 := padicValInt.eq_zero_of_not_dvd fun hd =>
        h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Int.ofNat_dvd_left.mp hd, hn0⟩)
      rw [Finset.erase_eq_of_notMem h3, v0, pow_zero, mul_one]
  have per : ∏ p ∈ n.natAbs.primeFactors.erase 3, (p : ℤ) ^ padicValInt p n =
      (∏ p ∈ n.natAbs.primeFactors.erase 3, (p : ℤ) ^ e p) *
        ∏ p ∈ n.natAbs.primeFactors.erase 3, (p : ℤ) ^ (padicValInt p n - e p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => by rw [← pow_add, Nat.add_sub_of_le (he p hp)]
  have p3 : (3 : ℤ) ^ padicValInt 3 n = 3 ^ e3 * 3 ^ (padicValInt 3 n - e3) := by
    rw [← pow_add, Nat.add_sub_of_le he3]
  calc n = _ := fac
    _ = _ := by rw [split, per, p3]; ring

/-- The residual away from `3`. -/
noncomputable def awayResidual (g : Grid ℤ) : ℤ :=
  ∏ p ∈ awayPrimes g, (p : ℤ) ^ (padicValInt p (SixGaps.gapProduct g) - primeCredit p g)

/-- The residual `Δ / M`. -/
noncomputable def residual (g : Grid ℤ) : ℤ :=
  awayResidual g * 3 ^ (padicValInt 3 (SixGaps.gapProduct g) - threeCredit g)

theorem gapProduct_eq {g : Grid ℤ} (hg : SortedRootGrid g) :
    SixGaps.gapProduct g = creditProduct g * residual g := by
  unfold creditProduct creditAway residual awayResidual awayPrimes
  exact factor_split (gapProduct_pos hg) (fun p => primeCredit p g) (threeCredit g)
    (fun p hp => by
      have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)⟩
      exact primeCredit_le hg p)
    (threeCredit_le hg)

theorem creditProduct_pos (g : Grid ℤ) : 0 < creditProduct g := by
  unfold creditProduct creditAway
  exact mul_pos (Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (prime_of_away hp).pos) _)
    (pow_pos (by norm_num) _)

theorem creditProduct_dvd_gapProduct {g : Grid ℤ} (hg : SortedRootGrid g) :
    creditProduct g ∣ SixGaps.gapProduct g :=
  Dvd.intro _ (gapProduct_eq hg).symm

theorem residual_eq_div {g : Grid ℤ} (hg : SortedRootGrid g) :
    residual g = SixGaps.gapProduct g / creditProduct g :=
  Int.eq_ediv_of_mul_eq_right (creditProduct_pos g).ne' (gapProduct_eq hg).symm

theorem residual_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < residual g := by
  have h := gapProduct_pos hg
  rw [gapProduct_eq hg] at h
  exact pos_of_mul_pos_right h (creditProduct_pos g).le

-- The residual exponents

/-- At a prime `p ≠ 3` prime to all nine roots, the residual exponent is the sum of the gap
valuations of the incompatible row and column pairs. -/
theorem residual_exp_unit {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime]
    (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j) :
    padicValInt p (SixGaps.gapProduct g) - primeCredit p g =
      missed p (Matrix.of g) + missed p (Matrix.of g)ᵀ := by
  have h1 := credit_add_missed p (Matrix.of g)
  have h2 := credit_add_missed p (Matrix.of g)ᵀ
  rw [val_gapProduct hg, rows_sum, cols_sum]
  unfold primeCredit colCredit
  rw [if_pos hu]
  omega

/-- At a prime dividing a root nothing is credited. -/
theorem residual_exp_nonunit {g : Grid ℤ} {p : ℕ} (h : ∃ i j, (p : ℤ) ∣ g i j) :
    padicValInt p (SixGaps.gapProduct g) - primeCredit p g =
      padicValInt p (SixGaps.gapProduct g) := by
  unfold primeCredit
  obtain ⟨i, j, hij⟩ := h
  rw [if_neg fun hu => hu i j hij, Nat.sub_zero]

theorem residual_exp_three_nonunit {g : Grid ℤ} (h : ∃ i j, (3 : ℤ) ∣ g i j) :
    padicValInt 3 (SixGaps.gapProduct g) - threeCredit g = padicValInt 3 (SixGaps.gapProduct g) := by
  unfold threeCredit
  obtain ⟨i, j, hij⟩ := h
  rw [if_neg fun hu => hu i j hij, Nat.sub_zero]

/-- Cubing is injective on units modulo a prime `p ≡ 2 (mod 3)`. -/
theorem cube_inj_inert {p : ℕ} [Fact p.Prime] (h2 : p % 3 = 2) {x y : ℤ} (hx : ¬ (p : ℤ) ∣ x)
    (h : (p : ℤ) ∣ y ^ 3 - x ^ 3) : (p : ℤ) ∣ y - x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx h ⊢
  push_cast at hx h ⊢
  have hb3 : (y : ZMod p) ^ 3 = (x : ZMod p) ^ 3 := sub_eq_zero.mp h
  have hb : (y : ZMod p) ≠ 0 := by
    intro hy
    rw [hy] at hb3
    exact hx ((pow_eq_zero_iff (n := 3) (by norm_num)).mp (by rw [← hb3]; norm_num))
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = 3 * m + 1 := ⟨p / 3, by omega⟩
  have fa := ZMod.pow_card_sub_one_eq_one hx
  have fb := ZMod.pow_card_sub_one_eq_one hb
  rw [hm] at fa fb
  have e : ((x : ZMod p) ^ 3) ^ m * (y : ZMod p) = ((x : ZMod p) ^ 3) ^ m * (x : ZMod p) := by
    calc ((x : ZMod p) ^ 3) ^ m * (y : ZMod p) = (y : ZMod p) ^ (3 * m + 1) := by
          rw [← hb3]; ring
      _ = (x : ZMod p) ^ (3 * m + 1) := by rw [fb, fa]
      _ = ((x : ZMod p) ^ 3) ^ m * (x : ZMod p) := by ring
  rw [mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hx)) e, sub_self]

/-- At `p ≡ 2 (mod 3)` with unit roots every colliding row pair is compatible, with ratio `1`. -/
theorem inert_compat {p : ℕ} [Fact p.Prime] (h2 : p % 3 = 2) {X : Matrix (Fin 3) (Fin 3) ℤ}
    (h : RootDeterminant.AdditiveCubes X) (hu : ∀ i j, ¬ (p : ℤ) ∣ X i j) (i k : Fin 3)
    (hd : (p : ℤ) ∣ X k 0 ^ 3 - X i 0 ^ 3) : RowCompat p X i k := by
  refine ⟨hd, 1, fun m => ?_⟩
  rw [one_mul]
  refine cube_inj_inert h2 (hu i m) ?_
  have e : X k m ^ 3 - X i m ^ 3 = X k 0 ^ 3 - X i 0 ^ 3 := by
    have := h k m
    have := h i m
    linarith
  rwa [e]

open Classical in
theorem missed_eq_zero {p : ℕ} {X : Matrix (Fin 3) (Fin 3) ℤ}
    (hc : ∀ i k : Fin 3, i < k → (p : ℤ) ∣ X k 0 ^ 3 - X i 0 ^ 3 → RowCompat p X i k) :
    missed p X = 0 := by
  have z (i k : Fin 3) (hik : i < k) :
      (if RowCompat p X i k then 0 else padicValInt p (X k 0 ^ 3 - X i 0 ^ 3)) = 0 := by
    split_ifs with hr
    · rfl
    · exact padicValInt.eq_zero_of_not_dvd fun hd => hr (hc i k hik hd)
  unfold missed
  rw [z 0 1 (by decide), z 0 2 (by decide), z 1 2 (by decide)]

/-- No residual at a prime `p ≡ 2 (mod 3)` prime to all nine roots. -/
theorem inert_residual_exp {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime]
    (h2 : p % 3 = 2) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j) :
    padicValInt p (SixGaps.gapProduct g) - primeCredit p g = 0 := by
  have hX := RootDeterminant.additiveCubes_of_sortedRootGrid hg
  rw [residual_exp_unit hg p hu,
    missed_eq_zero (X := Matrix.of g) fun i k _ hd => inert_compat h2 hX hu i k hd,
    missed_eq_zero (X := (Matrix.of g)ᵀ) fun i k _ hd =>
      inert_compat h2 hX.transpose (fun i j => hu j i) i k hd]

/-- The number of the six gaps divisible by `3`. -/
def colliding (g : Grid ℤ) : ℕ :=
  (∑ s, if (3 : ℤ) ∣ SixGaps.gap g s then 1 else 0) +
    ∑ s, if (3 : ℤ) ∣ SixGaps.gap (SixGaps.transpose g) s then 1 else 0

theorem one_gap (L : ℤ) (hL : L ≠ 0) :
    (if (3 : ℤ) ∣ L then 1 else 0) + (padicValInt 3 L - 1) = padicValInt 3 L := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  split_ifs with h
  · have := ((padicValInt_dvd_iff (p := 3) 1 L).mp (by simpa using h)).resolve_left hL
    omega
  · simp [padicValInt.eq_zero_of_not_dvd (p := 3) (by exact_mod_cast h)]

/-- At `3` with all roots prime to `3`, exactly one `3` per gap divisible by `3` remains. -/
theorem residual_exp_three {g : Grid ℤ} (hg : SortedRootGrid g)
    (hu : ∀ i j, ¬ (3 : ℤ) ∣ g i j) :
    padicValInt 3 (SixGaps.gapProduct g) - threeCredit g = colliding g := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have r0 := one_gap _ (gap_pos hg 0).1.ne'
  have r1 := one_gap _ (gap_pos hg 1).1.ne'
  have r2 := one_gap _ (gap_pos hg 2).1.ne'
  have c0 := one_gap _ (gap_pos hg 0).2.ne'
  have c1 := one_gap _ (gap_pos hg 1).2.ne'
  have c2 := one_gap _ (gap_pos hg 2).2.ne'
  rw [val_gapProduct hg]
  unfold threeCredit colliding
  rw [if_pos hu]
  simp only [Fin.sum_univ_three]
  omega

theorem colliding_le (g : Grid ℤ) : colliding g ≤ 6 := by
  unfold colliding
  simp only [Fin.sum_univ_three]
  split_ifs <;> omega

theorem three_exp_le {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (3 : ℤ) ∣ g i j) :
    padicValInt 3 (SixGaps.gapProduct g) - threeCredit g ≤ 6 :=
  (residual_exp_three hg hu).trans_le (colliding_le g)

-- Lower bounds on the residual

/-- The lcm bound, divided by `M`. -/
theorem residual_lower_gcd {g : Grid ℤ} (hg : SortedRootGrid g) :
    26244 * g 0 0 ^ 15 ≤ 62 * (Int.gcd 36 (creditProduct g) : ℤ) * residual g := by
  have hM := creditProduct_pos g
  have hb := credit_bound hg
  rw [gapProduct_eq hg, ← Int.coe_lcm] at hb
  have hgl : (Int.gcd 36 (creditProduct g) : ℤ) * (Int.lcm 36 (creditProduct g) : ℤ) =
      36 * creditProduct g := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) (Int.gcd_mul_lcm 36 (creditProduct g))
    simp only [Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hM] at h
    rw [h]
    norm_num
  have hG : (0 : ℤ) ≤ Int.gcd 36 (creditProduct g) := by positivity
  have H := mul_le_mul_of_nonneg_left hb hG
  have key : 26244 * g 0 0 ^ 15 * creditProduct g ≤
      62 * (Int.gcd 36 (creditProduct g) : ℤ) * residual g * creditProduct g := by
    have e : (Int.gcd 36 (creditProduct g) : ℤ) *
        (729 * g 0 0 ^ 15 * (Int.lcm 36 (creditProduct g) : ℤ)) =
        26244 * g 0 0 ^ 15 * creditProduct g := by
      calc _ = 729 * g 0 0 ^ 15 *
            ((Int.gcd 36 (creditProduct g) : ℤ) * (Int.lcm 36 (creditProduct g) : ℤ)) := by ring
        _ = _ := by rw [hgl]; ring
    rw [← e]
    exact H.trans_eq (by ring)
  exact le_of_mul_le_mul_right key hM

theorem residual_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    729 * g 0 0 ^ 15 ≤ 62 * residual g := by
  have h := residual_lower_gcd hg
  have hG : (Int.gcd 36 (creditProduct g) : ℤ) ≤ 36 :=
    Int.le_of_dvd (by norm_num) (Int.gcd_dvd_left 36 (creditProduct g))
  have hQ := residual_pos hg
  nlinarith [mul_le_mul_of_nonneg_right hG hQ.le]

/-- The height bound of `RootHeightCredit`, divided by `M`. -/
theorem residual_height {g : Grid ℤ} (hg : SortedRootGrid g) : 5 * 10 ^ 25 < residual g := by
  have h := RootHeightCredit.uniform_residual_bound hg (creditProduct_dvd hg)
  rw [gapProduct_eq hg, mul_comm (creditProduct g)] at h
  exact lt_of_mul_lt_mul_right h (creditProduct_pos g).le

-- The compatible branch

/-- Every prime dividing `Δ` is prime to all nine roots. -/
def RootsPrimeToGaps (g : Grid ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ SixGaps.gapProduct g → ∀ i j, ¬ (p : ℤ) ∣ g i j

/-- At every prime `p ≡ 1 (mod 3)` dividing `Δ`, every colliding row pair and every colliding
column pair is compatible. -/
def SplitCompatible (g : Grid ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 → (p : ℤ) ∣ SixGaps.gapProduct g →
    (∀ i k : Fin 3, i < k → (p : ℤ) ∣ g k 0 ^ 3 - g i 0 ^ 3 → RowCompat p (Matrix.of g) i k) ∧
    (∀ j l : Fin 3, j < l → (p : ℤ) ∣ g 0 l ^ 3 - g 0 j ^ 3 → RowCompat p (Matrix.of g)ᵀ j l)

theorem awayResidual_eq_one {g : Grid ℤ} (hg : SortedRootGrid g) (hu : RootsPrimeToGaps g)
    (hs : SplitCompatible g) : awayResidual g = 1 := by
  unfold awayResidual
  refine Finset.prod_eq_one fun p hp => ?_
  have pp := prime_of_away hp
  have : Fact p.Prime := ⟨pp⟩
  have pd : (p : ℤ) ∣ SixGaps.gapProduct g :=
    Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
  have units := hu p pp pd
  have compat : (∀ i k : Fin 3, i < k → (p : ℤ) ∣ Matrix.of g k 0 ^ 3 - Matrix.of g i 0 ^ 3 →
        RowCompat p (Matrix.of g) i k) ∧
      (∀ i k : Fin 3, i < k → (p : ℤ) ∣ (Matrix.of g)ᵀ k 0 ^ 3 - (Matrix.of g)ᵀ i 0 ^ 3 →
        RowCompat p (Matrix.of g)ᵀ i k) := by
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h0 | h1 | h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm (Finset.ne_of_mem_erase hp)
    · exact hs p pp h1 pd
    · have hX := RootDeterminant.additiveCubes_of_sortedRootGrid hg
      exact ⟨fun i k _ hd => inert_compat h2 hX units i k hd,
        fun i k _ hd => inert_compat h2 hX.transpose (fun i j => units j i) i k hd⟩
  rw [residual_exp_unit hg p units, missed_eq_zero (X := Matrix.of g) compat.1,
    missed_eq_zero (X := (Matrix.of g)ᵀ) compat.2]
  simp

theorem branch_residual {g : Grid ℤ} (hg : SortedRootGrid g) (hu : RootsPrimeToGaps g)
    (hs : SplitCompatible g) :
    residual g = 3 ^ (padicValInt 3 (SixGaps.gapProduct g) - threeCredit g) ∧
      residual g ≤ 729 := by
  have e : residual g = 3 ^ (padicValInt 3 (SixGaps.gapProduct g) - threeCredit g) := by
    unfold residual
    rw [awayResidual_eq_one hg hu hs, one_mul]
  have h6 : padicValInt 3 (SixGaps.gapProduct g) - threeCredit g ≤ 6 := by
    by_cases h3 : ((3 : ℕ) : ℤ) ∣ SixGaps.gapProduct g
    · exact three_exp_le hg (by simpa using hu 3 Nat.prime_three h3)
    · rw [padicValInt.eq_zero_of_not_dvd h3]
      omega
  refine ⟨e, ?_⟩
  rw [e]
  calc (3 : ℤ) ^ (padicValInt 3 (SixGaps.gapProduct g) - threeCredit g) ≤ 3 ^ 6 :=
        pow_le_pow_right₀ (by norm_num) h6
    _ = 729 := by norm_num

/-- On the compatible branch `Δ ≤ 729 · M`. -/
theorem branch_bound {g : Grid ℤ} (hg : SortedRootGrid g) (hu : RootsPrimeToGaps g)
    (hs : SplitCompatible g) : SixGaps.gapProduct g ≤ 729 * creditProduct g := by
  rw [gapProduct_eq hg, mul_comm (729 : ℤ)]
  exact mul_le_mul_of_nonneg_left (branch_residual hg hu hs).2 (creditProduct_pos g).le

/-- No sorted root grid lies on the compatible branch. -/
theorem branch_excluded {g : Grid ℤ} (hg : SortedRootGrid g) (hu : RootsPrimeToGaps g)
    (hs : SplitCompatible g) : False :=
  absurd (branch_bound hg hu hs) (not_le.mpr (RootHeightCredit.residual_exceeds_729 hg))

/-- With all roots prime to `3`, the residual away from `3` exceeds `5 · 10²⁵ / 729`. -/
theorem awayResidual_lower {g : Grid ℤ} (hg : SortedRootGrid g)
    (hu : ∀ i j, ¬ (3 : ℤ) ∣ g i j) : 5 * 10 ^ 25 < 729 * awayResidual g := by
  have h := residual_height hg
  have hA : 0 ≤ awayResidual g := by
    unfold awayResidual
    exact Finset.prod_nonneg fun p hp => pow_nonneg (by exact_mod_cast (prime_of_away hp).pos.le) _
  have h3 : (3 : ℤ) ^ (padicValInt 3 (SixGaps.gapProduct g) - threeCredit g) ≤ 729 :=
    calc (3 : ℤ) ^ (padicValInt 3 (SixGaps.gapProduct g) - threeCredit g) ≤ 3 ^ 6 :=
          pow_le_pow_right₀ (by norm_num) (three_exp_le hg hu)
      _ = 729 := by norm_num
  unfold residual at h
  nlinarith [mul_le_mul_of_nonneg_left h3 hA]

#print axioms gapProduct_eq
#print axioms creditProduct_dvd_gapProduct
#print axioms residual_eq_div
#print axioms residual_exp_unit
#print axioms residual_exp_nonunit
#print axioms residual_exp_three_nonunit
#print axioms inert_residual_exp
#print axioms residual_exp_three
#print axioms residual_lower_gcd
#print axioms residual_lower
#print axioms residual_height
#print axioms branch_bound
#print axioms branch_excluded
#print axioms awayResidual_lower

end OMA.SemiMagicCubes.ResidualGapProduct

/- ## Status (2026-11-30)

Checked with pinned Lean 4.33.1 (formal-conjectures 9097e2f9) against the README import order
extended by `SplitGapDeterminant ThreeGapDeterminant AllGapDeterminant SparseGapCompletion
RootHeightCredit ResidualGapProduct`: exit 0, no warnings; every axiom report lists only
`propext`, `Classical.choice` and `Quot.sound`; no `sorry`, `native_decide` or new axioms.

Proved for every sorted integer root grid: `Δ = M · residual` with the residual exponents
above, `M ∣ Δ`, `5 · 10²⁵ < Δ / M`, `729 · a¹⁵ ≤ 62 · Δ / M`, and the exclusion of the
compatible branch (every prime of `Δ` prime to all roots, every split collision compatible).
-/
