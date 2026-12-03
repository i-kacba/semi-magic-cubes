import ExclusiveDiagonalHeightArith
import ExclusiveDiagonalHeightDescent
import ExclusiveDiagonalReduction

/-! # The naive height on `E : y² = x³ + 784` has descent

`hx P = H(x(P))` (and `1` at `0`). This file proves `HeightDescent hx`:

* `hx_finite`: finitely many points of bounded height (a point is determined by `x` and the sign
  of `y`);
* `trans_bound`: for every fixed `Q`, `hx (S + Q) ≤ C_Q · hx(S)⁶` whenever `S + Q ≠ 0`
  (chord formula and `H(y)² ≤ 1568 H(x)³`);
* `triple_bound`: `hx(R)⁹ ≤ C₁ · hx(3R)` whenever `3R ≠ 0`, from the closed form
  `x(3R) = (x⁹ − 96·784x⁶ + 48·784²x³ + 64·784³)/(9x²(x³ + 4·784)²)` and `triple_height`;
* `torsion3`: a point with `3R = 0` has height 1.

Combined with `finiteIndex_of_descent` and `weak3` this gives `FiniteIndex`
(`ExclusiveDiagonalHeightRow`).
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalHeight

open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalKummer ExclusiveDiagonalHeightDescent
  ExclusiveDiagonalReduction

/-- The height of a point. -/
def hx : E.Point → ℕ
  | .zero => 1
  | .some x _ _ => H x

theorem one_le_hx (P : E.Point) : 1 ≤ hx P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact le_rfl
  · exact one_le_H x

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 + 784 := eqn_c h.1

/- ## Two cube facts -/

private theorem v7_784 : padicValRat 7 (784 : ℚ) = 2 := by
  have : (784 : ℚ) = (7 : ℚ) ^ 2 * 16 := by norm_num
  have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h77 : padicValRat 7 (7 : ℚ) = 1 := by
    have := padicValRat.self (p := 7) (by norm_num); simpa using this
  rw [this, padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h77]
  have : padicValRat 7 (16 : ℚ) = 0 := by
    rw [show (16 : ℚ) = ((16 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rfl
  rw [this]; norm_num

private theorem v7_3136 : padicValRat 7 (3136 : ℚ) = 2 := by
  have : (3136 : ℚ) = (7 : ℚ) ^ 2 * 64 := by norm_num
  have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h77 : padicValRat 7 (7 : ℚ) = 1 := by
    have := padicValRat.self (p := 7) (by norm_num); simpa using this
  rw [this, padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h77]
  have : padicValRat 7 (64 : ℚ) = 0 := by
    rw [show (64 : ℚ) = ((64 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rfl
  rw [this]; norm_num

private theorem not_cube {c : ℚ} (hc : padicValRat 7 c = 2) (x : ℚ) : x ^ 3 ≠ -c := by
  have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have c0 : c ≠ 0 := by rintro rfl; simp at hc
  have x0 : x ≠ 0 := by rintro rfl; apply c0; linear_combination h
  have := congrArg (padicValRat 7) h
  rw [padicValRat.pow, padicValRat.neg, hc] at this
  omega

theorem no_two_torsion (x : ℚ) : x ^ 3 + 784 ≠ 0 := fun h =>
  not_cube v7_784 x (by linear_combination h)

theorem no_cube_3136 (x : ℚ) : x ^ 3 + 4 * 784 ≠ 0 := fun h =>
  not_cube v7_3136 x (by linear_combination h)

theorem y_ne_zero {x y : ℚ} (h : E.Nonsingular x y) : y ≠ 0 := by
  rintro rfl
  apply no_two_torsion x
  have := eqn h
  linear_combination -this

/- ## Finiteness -/

private def code : E.Point → Option (ℤ × ℕ × Bool)
  | .zero => none
  | .some x y _ => some (x.num, x.den, decide (0 ≤ y))

private theorem code_inj : Function.Injective code := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e
  · rfl
  · simp [code] at e
  · simp [code] at e
  · simp only [code, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at e
    obtain ⟨en, ed, es⟩ := e
    have hx : x = x' := Rat.ext en ed
    subst hx
    have hy : y = y' := by
      have e1 := eqn h
      have e2 := eqn h'
      have : (y - y') * (y + y') = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.mp this with h0 | h0
      · exact sub_eq_zero.mp h0
      · have : y = -y' := by linear_combination h0
        subst this
        rcases le_or_gt 0 y' with hy' | hy'
        · have := es.mpr hy'
          linarith
        · have := es.not.mpr (not_le.mpr hy')
          linarith
    subst hy
    rfl

theorem hx_finite (B : ℕ) : {P : E.Point | hx P ≤ B}.Finite := by
  let S : Set (Option (ℤ × ℕ × Bool)) :=
    insert none (Option.some '' (Set.Icc (-(B : ℤ)) B ×ˢ Set.Iic B ×ˢ Set.univ))
  have hS : S.Finite :=
    ((Set.finite_Icc _ _).prod ((Set.finite_Iic _).prod Set.finite_univ)).image _ |>.insert none
  refine (hS.preimage code_inj.injOn).subset ?_
  rintro (_ | ⟨x, y, h⟩) hP
  · exact Set.mem_insert _ _
  · simp only [Set.mem_setOf_eq, hx, H] at hP
    refine Set.mem_insert_of_mem _ ⟨(x.num, x.den, decide (0 ≤ y)), ⟨?_, ?_, trivial⟩, rfl⟩
    · have := le_of_max_le_left hP
      constructor <;> omega
    · exact le_of_max_le_right hP

/- ## Translation by a fixed point -/

theorem H_y {x y : ℚ} (h : y ^ 2 = x ^ 3 + 784) : H y ^ 2 ≤ 1568 * H x ^ 3 := by
  rw [← H_sq, h]
  calc H (x ^ 3 + 784) ≤ 2 * H (x ^ 3) * H 784 := H_add _ _
    _ ≤ 2 * H x ^ 3 * 784 := by
        rw [show (784 : ℚ) = ((784 : ℕ) : ℚ) by norm_num, H_natCast 784 (by norm_num)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (H_pow x 3))
    _ = 1568 * H x ^ 3 := by ring

/-- The chord bound: `H(x(S + Q)) ≤ C · H(x(S))⁶` for `x(S) ≠ x(Q)`. -/
theorem chord_bound {x y x₀ y₀ : ℚ} (h : y ^ 2 = x ^ 3 + 784) :
    H (((y - y₀) / (x - x₀)) ^ 2 - x - x₀) ≤
      (4 * (16 * 1568 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀) * H x ^ 6 := by
  have hy := H_y h
  have hL : H ((y - y₀) / (x - x₀)) ≤ (2 * H y * H y₀) * (2 * H x * H x₀) :=
    (H_div _ _).trans (Nat.mul_le_mul (H_sub _ _) (H_sub _ _))
  have hL2 : H (((y - y₀) / (x - x₀)) ^ 2) ≤ 16 * 1568 * H y₀ ^ 2 * H x₀ ^ 2 * H x ^ 5 := by
    rw [H_sq]
    calc H ((y - y₀) / (x - x₀)) ^ 2 ≤ ((2 * H y * H y₀) * (2 * H x * H x₀)) ^ 2 :=
          Nat.pow_le_pow_left hL 2
      _ = 16 * H y ^ 2 * H y₀ ^ 2 * H x ^ 2 * H x₀ ^ 2 := by ring
      _ ≤ 16 * (1568 * H x ^ 3) * H y₀ ^ 2 * H x ^ 2 * H x₀ ^ 2 := by gcongr
      _ = 16 * 1568 * H y₀ ^ 2 * H x₀ ^ 2 * H x ^ 5 := by ring
  calc H (((y - y₀) / (x - x₀)) ^ 2 - x - x₀)
      ≤ 2 * H (((y - y₀) / (x - x₀)) ^ 2 - x) * H x₀ := H_sub _ _
    _ ≤ 2 * (2 * H (((y - y₀) / (x - x₀)) ^ 2) * H x) * H x₀ := by gcongr; exact H_sub _ _
    _ ≤ 2 * (2 * (16 * 1568 * H y₀ ^ 2 * H x₀ ^ 2 * H x ^ 5) * H x) * H x₀ := by gcongr
    _ = (4 * (16 * 1568 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀) * H x ^ 6 := by ring

/-- **Translation.** For every fixed `Q` there is `C` with `hx (S + Q) ≤ C · hx(S)⁶`. -/
theorem trans_bound (Q : E.Point) :
    ∃ C : ℕ, ∀ S : E.Point, S + Q ≠ 0 → hx (S + Q) ≤ C * hx S ^ 6 := by
  rcases Q with _ | ⟨x₀, y₀, h₀⟩
  · refine ⟨1, fun S _ => ?_⟩
    rw [← Affine.Point.zero_def, add_zero, one_mul]
    exact le_self_pow₀ (by exact_mod_cast one_le_hx S) (by norm_num)
  · set Q : E.Point := .some x₀ y₀ h₀
    refine ⟨max (hx Q) (max (hx (Q + Q)) (4 * (16 * 1568 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀)),
      fun S hS => ?_⟩
    have h6 : 1 ≤ hx S ^ 6 := Nat.one_le_pow _ _ (one_le_hx S)
    rcases S with _ | ⟨x, y, h⟩
    · rw [← Affine.Point.zero_def, zero_add]
      calc hx Q ≤ max (hx Q) _ := le_max_left _ _
        _ ≤ _ := Nat.le_mul_of_pos_right _ h6
    · by_cases hx0 : x = x₀
      · subst hx0
        have hy : y = y₀ ∨ y = -y₀ := by
          have e1 := eqn h
          have e2 := eqn h₀
          have : (y - y₀) * (y + y₀) = 0 := by linear_combination e1 - e2
          rcases mul_eq_zero.mp this with h0 | h0
          · left; linear_combination h0
          · right; linear_combination h0
        rcases hy with rfl | rfl
        · calc hx (Affine.Point.some x y h + Q) = hx (Q + Q) := rfl
            _ ≤ max (hx Q) (max (hx (Q + Q)) _) := le_max_of_le_right (le_max_left _ _)
            _ ≤ _ := Nat.le_mul_of_pos_right _ h6
        · exact absurd (Affine.Point.add_of_Y_eq rfl (by rw [negY_c])) hS
      · rw [Affine.Point.add_some (fun e => hx0 e.1)]
        simp only [hx]
        rw [addX_c, Affine.slope_of_X_ne hx0]
        calc H (((y - y₀) / (x - x₀)) ^ 2 - x - x₀)
            ≤ (4 * (16 * 1568 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀) * H x ^ 6 := chord_bound (eqn h)
          _ ≤ _ := Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_right _ _))

/- ## Tripling -/

def Fx (x : ℚ) : ℚ := x ^ 9 - 96 * 784 * x ^ 6 + 48 * 784 ^ 2 * x ^ 3 + 64 * 784 ^ 3
def Gx (x : ℚ) : ℚ := 9 * x ^ 2 * (x ^ 3 + 4 * 784) ^ 2

/-- The closed form of `3R` for a point with `x ≠ 0`. -/
theorem triple_some {x y : ℚ} (h : E.Nonsingular x y) (hx0 : x ≠ 0) :
    ∃ (x₃ y₃ : ℚ) (h₃ : E.Nonsingular x₃ y₃), (3 : ℕ) • (Affine.Point.some x y h) =
      Affine.Point.some x₃ y₃ h₃ ∧ x₃ = Fx x / Gx x := by
  have e := eqn h
  have y0 := y_ne_zero h
  have d0 := no_two_torsion x
  have d4 := no_cube_3136 x
  have hne : ¬ (x = x ∧ y = E.negY x y) := by
    rintro ⟨-, h'⟩; rw [negY_c] at h'; apply y0; linear_combination h' / 2
  set L := E.slope x x y y with hLdef
  have hL : L = 3 * x ^ 2 / (2 * y) := by
    rw [hLdef, Affine.slope_of_Y_ne rfl (fun h' => hne ⟨rfl, h'⟩)]
    simp only [negY_c, curve_a₁, curve_a₂, curve_a₄]
    ring
  have hL2 : L ^ 2 = 9 * x ^ 4 / (4 * (x ^ 3 + 784)) := by
    rw [hL, div_pow, mul_pow, ← e]; ring
  have hLy : L * y = 3 * x ^ 2 / 2 := by rw [hL]; field_simp
  set x₂ := E.addX x x L with hx2def
  set y₂ := E.addY x x y L with hy2def
  have hx2 : x₂ = 9 * x ^ 4 / (4 * (x ^ 3 + 784)) - 2 * x := by
    rw [hx2def, addX_c, hL2]; ring
  have hy2 : y₂ = -(L * (x₂ - x) + y) := by
    simp only [hy2def, hx2def, addY_c, addX_c] <;> ring
  have hδ : x₂ - x = -3 * x * (x ^ 3 + 4 * 784) / (4 * (x ^ 3 + 784)) := by
    rw [hx2]; field_simp; ring
  have δ0 : x₂ - x ≠ 0 := by
    rw [hδ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx0) d4)
      (mul_ne_zero (by norm_num) d0)
  have h2 : (2 : ℕ) • (Affine.Point.some x y h : E.Point) =
      Affine.Point.some x₂ y₂ (Affine.nonsingular_add h h hne) := by
    rw [two_nsmul, Affine.Point.add_some hne]
  have hne2 : ¬ (x₂ = x ∧ y₂ = E.negY x y) := fun e' => δ0 (sub_eq_zero.mpr e'.1)
  set L' := E.slope x₂ x y₂ y with hL'def
  have hL' : L' = -L - 2 * y / (x₂ - x) := by
    rw [hL'def, Affine.slope_of_X_ne (fun e' => δ0 (sub_eq_zero.mpr e')), hy2]
    field_simp
    ring
  have hL'2 : L' ^ 2 = 9 * x ^ 4 / (4 * (x ^ 3 + 784)) + 4 * (3 * x ^ 2 / 2) / (x₂ - x) +
      4 * (x ^ 3 + 784) / (x₂ - x) ^ 2 := by
    rw [hL', ← hL2, ← hLy, ← e]
    field_simp
    ring
  refine ⟨E.addX x₂ x L', E.addY x₂ x y₂ L',
    Affine.nonsingular_add (Affine.nonsingular_add h h hne) h hne2, ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, h2, Affine.Point.add_some hne2]
  · rw [addX_c, hL'2, hδ, hx2, Fx, Gx]
    field_simp
    ring

/-- Points killed by 3 have height 1. -/
theorem torsion3 (R : E.Point) (h3 : (3 : ℕ) • R = 0) : hx R = 1 := by
  rcases R with _ | ⟨x, y, h⟩
  · rfl
  · by_cases hx0 : x = 0
    · simp [hx, H, hx0]
    · obtain ⟨x₃, y₃, h₃, e3, -⟩ := triple_some h hx0
      rw [e3] at h3
      exact absurd h3 (Affine.Point.some_ne_zero _)

/-- **Tripling.** `hx(R)⁹ ≤ C₁ · hx(3R)` whenever `3R ≠ 0`. -/
theorem triple_bound (R : E.Point) (h3 : (3 : ℕ) • R ≠ 0) :
    hx R ^ 9 ≤ C₁.toNat * hx ((3 : ℕ) • R) := by
  rcases R with _ | ⟨x, y, h⟩
  · exact absurd (by rw [← Affine.Point.zero_def, nsmul_zero]) h3
  by_cases hx0 : x = 0
  · exfalso
    apply h3
    have e := eqn h
    subst hx0
    have hy : y = 28 ∨ y = -28 := by
      have : (y - 28) * (y + 28) = 0 := by linear_combination e
      rcases mul_eq_zero.mp this with h0 | h0
      · left; linear_combination h0
      · right; linear_combination h0
    rcases hy with rfl | rfl
    · exact three_T
    · have : (Affine.Point.some 0 (-28) h : E.Point) = -T := by
        rw [T, Affine.Point.neg_some]; congr 1; rw [negY_c]
      rw [this]; simp [three_T]
  obtain ⟨x₃, y₃, h₃, e3, hx3⟩ := triple_some h hx0
  rw [e3]
  simp only [hx]
  -- integral data
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = x.num := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℤ, b = x.den := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hb']; exact_mod_cast x.den_pos
  have cop : IsCoprime a b := by
    rw [ha, hb']
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_eq_natAbs]; simpa using x.reduced)
  have hxab : x = a / b := by rw [ha, hb']; exact (Rat.num_div_den x).symm
  have bq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hFab : ((Fab a b : ℤ) : ℚ) = (b : ℚ) ^ 9 * Fx x := by
    rw [hxab, Fx, Fab]; push_cast; field_simp; ring
  have hGab : ((Gab a b : ℤ) : ℚ) = (b : ℚ) ^ 9 * Gx x := by
    rw [hxab, Gx, Gab]; push_cast; field_simp; ring
  have Gx0 : Gx x ≠ 0 := by
    rw [Gx]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0))
      (pow_ne_zero _ (no_cube_3136 x))
  have hG : Gab a b ≠ 0 := by
    intro h0
    have := hGab
    rw [h0, Int.cast_zero] at this
    exact mul_ne_zero (pow_ne_zero 9 bq) Gx0 this.symm
  have hq : x₃ * Gab a b = Fab a b := by
    have : (x₃ * Gab a b : ℚ) = Fab a b := by
      rw [hGab, hFab, hx3]; field_simp
    exact_mod_cast this
  have key := triple_height hb cop hG hq
  -- convert to `ℕ`
  have e1 : (H x : ℤ) = max |a| b := by
    rw [ha, hb']; unfold H; push_cast <;> rfl
  have e2 : (H x₃ : ℤ) = max |x₃.num| x₃.den := by
    unfold H; push_cast <;> rfl
  have C0 : (0 : ℤ) ≤ C₁ := by rw [C₁]; norm_num
  have : ((H x ^ 9 : ℕ) : ℤ) ≤ ((C₁.toNat * H x₃ : ℕ) : ℤ) := by
    push_cast
    rw [e1, e2, Int.toNat_of_nonneg C0]
    exact key
  exact_mod_cast this

/- ## Descent -/

/-- **The naive height has descent on `E`.** -/
theorem heightDescent : HeightDescent hx := by
  refine ⟨hx_finite, ?_⟩
  choose Ctr hCtr using trans_bound
  set B₀ := C₁.toNat * ∑ n ∈ Finset.range 3, ∑ t ∈ Finset.range 3,
    Ctr (-((n : ℤ) • G + t • T)) + 1 with hB₀
  refine ⟨B₀, fun R Q hQ => ?_⟩
  obtain ⟨n, t, hn, ht, rfl⟩ := hQ
  set Q := (n : ℤ) • G + t • T
  by_cases h3 : (3 : ℕ) • R = 0
  · rw [torsion3 R h3]
    exact le_max_of_le_right (by omega)
  set P := Q + (3 : ℕ) • R
  have e3 : (3 : ℕ) • R = P + -Q := by simp [P]
  have hP : P + -Q ≠ 0 := by rw [← e3]; exact h3
  have hC : Ctr (-Q) ≤ ∑ n ∈ Finset.range 3, ∑ t ∈ Finset.range 3,
      Ctr (-((n : ℤ) • G + t • T)) := by
    have i1 := Finset.single_le_sum (f := fun t : ℕ => Ctr (-((n : ℤ) • G + t • T)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
    have i2 := Finset.single_le_sum
      (f := fun n : ℕ => ∑ t ∈ Finset.range 3, Ctr (-((n : ℤ) • G + t • T)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
    exact i1.trans i2
  have chain : hx R ^ 9 ≤ B₀ * hx P ^ 6 := by
    calc hx R ^ 9 ≤ C₁.toNat * hx ((3 : ℕ) • R) := triple_bound R h3
      _ ≤ C₁.toNat * (Ctr (-Q) * hx P ^ 6) := by
          rw [e3]; exact Nat.mul_le_mul_left _ (hCtr (-Q) P hP)
      _ ≤ B₀ * hx P ^ 6 := by
          rw [← mul_assoc, hB₀]
          exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hC).trans (Nat.le_succ _))
  rcases le_or_gt (hx R) (hx P) with hle | hlt
  · exact le_max_of_le_left hle
  · apply le_max_of_le_right
    have h1 := one_le_hx R
    have : hx R ^ 6 * hx R ^ 3 ≤ hx R ^ 6 * B₀ := by
      calc hx R ^ 6 * hx R ^ 3 = hx R ^ 9 := by ring
        _ ≤ B₀ * hx P ^ 6 := chain
        _ ≤ B₀ * hx R ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le 6)
        _ = hx R ^ 6 * B₀ := by ring
    have h3' : hx R ^ 3 ≤ B₀ := Nat.le_of_mul_le_mul_left this (by positivity)
    calc hx R ≤ hx R ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ B₀ := h3'

#print axioms hx_finite
#print axioms trans_bound
#print axioms triple_some
#print axioms triple_bound
#print axioms heightDescent

end OMA.SemiMagicCubes.ExclusiveDiagonalHeight
