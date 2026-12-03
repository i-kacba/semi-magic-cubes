import ExclusiveDiagonal1406HeightArith
import ExclusiveDiagonal1406Curve
import ExclusiveDiagonal3926Height

/-! # Weak 3-generation gives `FiniteIndex1406`

On `E₆ : y² = x³ + 31629376`, with `P₁, P₂, T` from `ExclusiveDiagonal1406Curve`. This file is
the same argument as `ExclusiveDiagonal3926Height`, with `D = 16·1406²`:

* The descent argument is the group-generic `ExclusiveDiagonal3926Height.finiteIndex_of_height`.
* `hx3_finite`, `trans_bound3`, `triple_bound3`, `heightDescent3`: the naive height
  `hx(P) = H(x(P))` has finite sublevel sets and descends over the 27 representatives
  `iP₁ + jP₂ + tT` (`i, j, t < 3`). The tripling bound is
  `ExclusiveDiagonal1406HeightArith.triple_height6`.
* `finiteIndex_of_weak3`: `Weak3_1406` (`E₆(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E₆(ℚ)`) implies
  `FiniteIndex1406`.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406Height

open WeierstrassCurve ExclusiveDiagonal1406Curve ExclusiveDiagonal1406HeightArith
open ExclusiveDiagonal3926Height (finiteIndex_of_height)
open ExclusiveDiagonalMW (curve curve_a₁ curve_a₂ curve_a₃ curve_a₄ curve_a₆ nsmul_mod3)
open ExclusiveDiagonalReduction (negY_c addX_c addY_c)
open ExclusiveDiagonalHeight (H one_le_H H_add H_sub H_div H_sq H_pow H_natCast)

/- ## Weak 3-generation on `E₆` -/

/-- **Weak 3-generation**: `E₆(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E₆(ℚ)`. -/
def Weak3_1406 : Prop :=
  ∀ P : E6.Point, ∃ i j : ℤ, ∃ t : ℕ, ∃ R : E6.Point, P = i • P1 + j • P2 + t • T6 + (3 : ℕ) • R

/-- The subgroup `ℤP₁ + ℤP₂ + ℤT`. -/
def span3 : AddSubgroup E6.Point where
  carrier := {Q | ∃ i j k : ℤ, Q = i • P1 + j • P2 + k • T6}
  add_mem' := by
    rintro _ _ ⟨i, j, k, rfl⟩ ⟨i', j', k', rfl⟩
    exact ⟨i + i', j + j', k + k', by simp only [add_zsmul]; abel⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨i, j, k, rfl⟩
    exact ⟨-i, -j, -k, by simp only [neg_zsmul]; abel⟩

theorem mem_span3 {Q : E6.Point} : Q ∈ span3 ↔ ∃ i j k : ℤ, Q = i • P1 + j • P2 + k • T6 :=
  Iff.rfl

/-- The 27 representatives `iP₁ + jP₂ + tT`, `i, j, t < 3`. -/
def reps3 : Set E6.Point :=
  {Q | ∃ i j t : ℕ, i < 3 ∧ j < 3 ∧ t < 3 ∧ Q = i • P1 + j • P2 + t • T6}

theorem reps3_sub : reps3 ⊆ span3 := by
  rintro _ ⟨i, j, t, -, -, -, rfl⟩
  exact ⟨i, j, t, by simp only [natCast_zsmul]⟩

theorem weak3_reps3 (hW : Weak3_1406) (P : E6.Point) :
    ∃ Q ∈ reps3, ∃ R : E6.Point, P = Q + (3 : ℕ) • R := by
  obtain ⟨i, j, t, R, hP⟩ := hW P
  refine ⟨(i % ((3 : ℕ) : ℤ)).toNat • P1 + (j % ((3 : ℕ) : ℤ)).toNat • P2 + (t % 3) • T6,
    ⟨_, _, _, by omega, by omega, Nat.mod_lt _ (by norm_num), rfl⟩,
    R + (i / ((3 : ℕ) : ℤ)) • P1 + (j / ((3 : ℕ) : ℤ)) • P2 + (t / 3) • T6, ?_⟩
  have ht : t • T6 = (t % 3) • T6 + (3 : ℕ) • ((t / 3) • T6) := by
    rw [smul_smul, ← add_nsmul, Nat.mod_add_div]
  rw [hP, split_zsmul (p := 3) (by norm_num) i P1, split_zsmul (p := 3) (by norm_num) j P2, ht]
  simp only [nsmul_add]
  abel

theorem zsmul_T6_nat (k : ℤ) : k • T6 = ((k % 3).toNat : ℕ) • T6 := by
  have h3 : (3 : ℤ) • T6 = 0 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul, three_T6]
  have e : k = k % 3 + 3 * (k / 3) := by omega
  have e3 : (3 * (k / 3)) • T6 = 0 := by rw [mul_comm, ← smul_smul, h3, zsmul_zero]
  conv_lhs => rw [e, add_zsmul, e3, add_zero]
  rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg k (by norm_num))]

/-- `FiniteIndex1406` from `Weak3_1406` and any height with descent over `reps3`. -/
theorem finiteIndex_of_weak3_height (hW : Weak3_1406) {h : E6.Point → ℕ}
    (hfin : ∀ B : ℕ, {P : E6.Point | h P ≤ B}.Finite)
    (hdes : ∃ B₀ : ℕ, ∀ R : E6.Point, ∀ Q ∈ reps3, h R ≤ max (h (Q + (3 : ℕ) • R)) B₀) :
    FiniteIndex1406 := by
  intro P
  obtain ⟨m, hm, hmem⟩ :=
    finiteIndex_of_height span3 reps3 reps3_sub (weak3_reps3 hW) h hfin hdes P
  obtain ⟨i, j, k, hk⟩ := mem_span3.mp hmem
  exact ⟨m, hm, i, j, (k % 3).toNat, by rw [hk, zsmul_T6_nat]⟩

/- ## The naive height on `E₆` -/

/-- The height of a point. -/
def hx6 : E6.Point → ℕ
  | .zero => 1
  | .some x _ _ => H x

theorem one_le_hx3 (P : E6.Point) : 1 ≤ hx6 P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact le_rfl
  · exact one_le_H x

theorem no_two_torsion3 (x : ℚ) : x ^ 3 + 31629376 ≠ 0 := fun h =>
  no_cube (x := x) (Or.inl rfl) (by linear_combination h)

theorem no_cube4 (x : ℚ) : x ^ 3 + 4 * 31629376 ≠ 0 := fun h =>
  no_cube (x := x) (Or.inr rfl) (by linear_combination h)

theorem y_ne_zero3 {x y : ℚ} (h : E6.Nonsingular x y) : y ≠ 0 := by
  rintro rfl
  apply no_two_torsion3 x
  have := eqn6 h
  linear_combination -this

/- ## Finiteness -/

private def code : E6.Point → Option (ℤ × ℕ × Bool)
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
      have e1 := eqn6 h
      have e2 := eqn6 h'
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

theorem hx3_finite (B : ℕ) : {P : E6.Point | hx6 P ≤ B}.Finite := by
  let S : Set (Option (ℤ × ℕ × Bool)) :=
    insert none (Option.some '' (Set.Icc (-(B : ℤ)) B ×ˢ Set.Iic B ×ˢ Set.univ))
  have hS : S.Finite :=
    ((Set.finite_Icc _ _).prod ((Set.finite_Iic _).prod Set.finite_univ)).image _ |>.insert none
  refine (hS.preimage code_inj.injOn).subset ?_
  rintro (_ | ⟨x, y, h⟩) hP
  · exact Set.mem_insert _ _
  · simp only [Set.mem_ofPred_eq, hx6, H] at hP
    refine Set.mem_insert_of_mem _ ⟨(x.num, x.den, decide (0 ≤ y)), ⟨?_, ?_, trivial⟩, rfl⟩
    · have := le_of_max_le_left hP
      constructor <;> omega
    · exact le_of_max_le_right hP

/- ## Translation by a fixed point -/

theorem H_y3 {x y : ℚ} (h : y ^ 2 = x ^ 3 + 31629376) : H y ^ 2 ≤ 63258752 * H x ^ 3 := by
  rw [← H_sq, h]
  calc H (x ^ 3 + 31629376) ≤ 2 * H (x ^ 3) * H 31629376 := H_add _ _
    _ ≤ 2 * H x ^ 3 * 31629376 := by
        rw [show (31629376 : ℚ) = ((31629376 : ℕ) : ℚ) by norm_num,
          H_natCast 31629376 (by norm_num)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (H_pow x 3))
    _ = 63258752 * H x ^ 3 := by ring

/-- The chord bound: `H(x(S + Q)) ≤ C · H(x(S))⁶` for `x(S) ≠ x(Q)`. -/
theorem chord_bound3 {x y x₀ y₀ : ℚ} (h : y ^ 2 = x ^ 3 + 31629376) :
    H (((y - y₀) / (x - x₀)) ^ 2 - x - x₀) ≤
      (4 * (16 * 63258752 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀) * H x ^ 6 := by
  have hy := H_y3 h
  have hL : H ((y - y₀) / (x - x₀)) ≤ (2 * H y * H y₀) * (2 * H x * H x₀) :=
    (H_div _ _).trans (Nat.mul_le_mul (H_sub _ _) (H_sub _ _))
  have hL2 : H (((y - y₀) / (x - x₀)) ^ 2) ≤
      16 * 63258752 * H y₀ ^ 2 * H x₀ ^ 2 * H x ^ 5 := by
    rw [H_sq]
    calc H ((y - y₀) / (x - x₀)) ^ 2 ≤ ((2 * H y * H y₀) * (2 * H x * H x₀)) ^ 2 :=
          Nat.pow_le_pow_left hL 2
      _ = 16 * H y ^ 2 * H y₀ ^ 2 * H x ^ 2 * H x₀ ^ 2 := by ring
      _ ≤ 16 * (63258752 * H x ^ 3) * H y₀ ^ 2 * H x ^ 2 * H x₀ ^ 2 := by gcongr
      _ = 16 * 63258752 * H y₀ ^ 2 * H x₀ ^ 2 * H x ^ 5 := by ring
  calc H (((y - y₀) / (x - x₀)) ^ 2 - x - x₀)
      ≤ 2 * H (((y - y₀) / (x - x₀)) ^ 2 - x) * H x₀ := H_sub _ _
    _ ≤ 2 * (2 * H (((y - y₀) / (x - x₀)) ^ 2) * H x) * H x₀ := by gcongr; exact H_sub _ _
    _ ≤ 2 * (2 * (16 * 63258752 * H y₀ ^ 2 * H x₀ ^ 2 * H x ^ 5) * H x) * H x₀ := by gcongr
    _ = (4 * (16 * 63258752 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀) * H x ^ 6 := by ring

/-- **Translation.** For every fixed `Q` there is `C` with `hx₃ (S + Q) ≤ C · hx₃(S)⁶`. -/
theorem trans_bound3 (Q : E6.Point) :
    ∃ C : ℕ, ∀ S : E6.Point, S + Q ≠ 0 → hx6 (S + Q) ≤ C * hx6 S ^ 6 := by
  rcases Q with _ | ⟨x₀, y₀, h₀⟩
  · refine ⟨1, fun S _ => ?_⟩
    rw [← Affine.Point.zero_def, add_zero, one_mul]
    exact le_self_pow₀ (by exact_mod_cast one_le_hx3 S) (by norm_num)
  · set Q : E6.Point := .some x₀ y₀ h₀
    refine ⟨max (hx6 Q) (max (hx6 (Q + Q)) (4 * (16 * 63258752 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀)),
      fun S hS => ?_⟩
    have h6 : 1 ≤ hx6 S ^ 6 := Nat.one_le_pow _ _ (one_le_hx3 S)
    rcases S with _ | ⟨x, y, h⟩
    · rw [← Affine.Point.zero_def, zero_add]
      calc hx6 Q ≤ max (hx6 Q) _ := le_max_left _ _
        _ ≤ _ := Nat.le_mul_of_pos_right _ h6
    · by_cases hx0 : x = x₀
      · subst hx0
        have hy : y = y₀ ∨ y = -y₀ := by
          have e1 := eqn6 h
          have e2 := eqn6 h₀
          have : (y - y₀) * (y + y₀) = 0 := by linear_combination e1 - e2
          rcases mul_eq_zero.mp this with h0 | h0
          · left; linear_combination h0
          · right; linear_combination h0
        rcases hy with rfl | rfl
        · calc hx6 (Affine.Point.some x y h + Q) = hx6 (Q + Q) := rfl
            _ ≤ max (hx6 Q) (max (hx6 (Q + Q)) _) := le_max_of_le_right (le_max_left _ _)
            _ ≤ _ := Nat.le_mul_of_pos_right _ h6
        · exact absurd (Affine.Point.add_of_Y_eq rfl (by rw [negY_c])) hS
      · rw [Affine.Point.add_some (fun e => hx0 e.1)]
        simp only [hx6]
        rw [addX_c, Affine.slope_of_X_ne hx0]
        calc H (((y - y₀) / (x - x₀)) ^ 2 - x - x₀)
            ≤ (4 * (16 * 63258752 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀) * H x ^ 6 :=
              chord_bound3 (eqn6 h)
          _ ≤ _ := Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_right _ _))

/- ## Tripling -/

def Fx6 (x : ℚ) : ℚ := x ^ 9 - 96 * 31629376 * x ^ 6 + 48 * 31629376 ^ 2 * x ^ 3 +
  64 * 31629376 ^ 3
def Gx6 (x : ℚ) : ℚ := 9 * x ^ 2 * (x ^ 3 + 4 * 31629376) ^ 2

/-- The closed form of `3R` for a point with `x ≠ 0`. -/
theorem triple_some3 {x y : ℚ} (h : E6.Nonsingular x y) (hx0 : x ≠ 0) :
    ∃ (x₃ y₃ : ℚ) (h₃ : E6.Nonsingular x₃ y₃), (3 : ℕ) • (Affine.Point.some x y h) =
      Affine.Point.some x₃ y₃ h₃ ∧ x₃ = Fx6 x / Gx6 x := by
  have e := eqn6 h
  have y0 := y_ne_zero3 h
  have d0 := no_two_torsion3 x
  have d4 := no_cube4 x
  have hne : ¬ (x = x ∧ y = E6.negY x y) := by
    rintro ⟨-, h'⟩; rw [negY_c] at h'; apply y0; linear_combination h' / 2
  set L := E6.slope x x y y with hLdef
  have hL : L = 3 * x ^ 2 / (2 * y) := by
    rw [hLdef, Affine.slope_of_Y_ne rfl (fun h' => hne ⟨rfl, h'⟩)]
    simp only [negY_c, curve_a₁, curve_a₂, curve_a₄]
    ring
  have hL2 : L ^ 2 = 9 * x ^ 4 / (4 * (x ^ 3 + 31629376)) := by
    rw [hL, div_pow, mul_pow, ← e]; ring
  have hLy : L * y = 3 * x ^ 2 / 2 := by rw [hL]; field_simp
  set x₂ := E6.addX x x L with hx2def
  set y₂ := E6.addY x x y L with hy2def
  have hx2 : x₂ = 9 * x ^ 4 / (4 * (x ^ 3 + 31629376)) - 2 * x := by
    rw [hx2def, addX_c, hL2]; ring
  have hy2 : y₂ = -(L * (x₂ - x) + y) := by
    simp only [hy2def, hx2def, addY_c, addX_c]
  have hδ : x₂ - x = -3 * x * (x ^ 3 + 4 * 31629376) / (4 * (x ^ 3 + 31629376)) := by
    rw [hx2]; field_simp; ring
  have δ0 : x₂ - x ≠ 0 := by
    rw [hδ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx0) d4)
      (mul_ne_zero (by norm_num) d0)
  have h2 : (2 : ℕ) • (Affine.Point.some x y h : E6.Point) =
      Affine.Point.some x₂ y₂ (Affine.nonsingular_add h h hne) := by
    rw [two_nsmul, Affine.Point.add_some hne]
  have hne2 : ¬ (x₂ = x ∧ y₂ = E6.negY x y) := fun e' => δ0 (sub_eq_zero.mpr e'.1)
  set L' := E6.slope x₂ x y₂ y with hL'def
  have hL' : L' = -L - 2 * y / (x₂ - x) := by
    rw [hL'def, Affine.slope_of_X_ne (fun e' => δ0 (sub_eq_zero.mpr e')), hy2]
    field_simp
    ring
  have hL'2 : L' ^ 2 = 9 * x ^ 4 / (4 * (x ^ 3 + 31629376)) + 4 * (3 * x ^ 2 / 2) / (x₂ - x) +
      4 * (x ^ 3 + 31629376) / (x₂ - x) ^ 2 := by
    rw [hL', ← hL2, ← hLy, ← e]
    field_simp
    ring
  refine ⟨E6.addX x₂ x L', E6.addY x₂ x y₂ L',
    Affine.nonsingular_add (Affine.nonsingular_add h h hne) h hne2, ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, h2, Affine.Point.add_some hne2]
  · rw [addX_c, hL'2, hδ, hx2, Fx6, Gx6]
    field_simp
    ring

/-- Points killed by 3 have height 1. -/
theorem torsion3_height (R : E6.Point) (h3 : (3 : ℕ) • R = 0) : hx6 R = 1 := by
  rcases R with _ | ⟨x, y, h⟩
  · rfl
  · by_cases hx0 : x = 0
    · simp [hx6, H, hx0]
    · obtain ⟨x₃, y₃, h₃, e3, -⟩ := triple_some3 h hx0
      rw [e3] at h3
      exact absurd h3 (Affine.Point.some_ne_zero _)

/-- **Tripling.** `hx₃(R)⁹ ≤ C₃ · hx₃(3R)` whenever `3R ≠ 0`. -/
theorem triple_bound3 (R : E6.Point) (h3 : (3 : ℕ) • R ≠ 0) :
    hx6 R ^ 9 ≤ C6.toNat * hx6 ((3 : ℕ) • R) := by
  rcases R with _ | ⟨x, y, h⟩
  · exact absurd (by rw [← Affine.Point.zero_def, nsmul_zero]) h3
  by_cases hx0 : x = 0
  · exfalso
    apply h3
    have e := eqn6 h
    subst hx0
    have hy : y = 5624 ∨ y = -5624 := by
      have : (y - 5624) * (y + 5624) = 0 := by linear_combination e
      rcases mul_eq_zero.mp this with h0 | h0
      · left; linear_combination h0
      · right; linear_combination h0
    rcases hy with rfl | rfl
    · exact three_T6
    · have : (Affine.Point.some 0 (-5624) h : E6.Point) = -T6 := by
        rw [T6, Affine.Point.neg_some]; congr 1; rw [negY_c]
      rw [this]; simp [three_T6]
  obtain ⟨x₃, y₃, h₃, e3, hx6'⟩ := triple_some3 h hx0
  rw [e3]
  simp only [hx6]
  -- integral data
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = x.num := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℤ, b = x.den := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hb']; exact_mod_cast x.den_pos
  have cop : IsCoprime a b := by
    rw [ha, hb']
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_eq_natAbs]; simpa using x.reduced)
  have hxab : x = a / b := by rw [ha, hb']; exact (Rat.num_div_den x).symm
  have bq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hFab : ((Fab6 a b : ℤ) : ℚ) = (b : ℚ) ^ 9 * Fx6 x := by
    rw [hxab, Fx6, Fab6]; push_cast; field_simp; ring
  have hGab : ((Gab6 a b : ℤ) : ℚ) = (b : ℚ) ^ 9 * Gx6 x := by
    rw [hxab, Gx6, Gab6]; push_cast; field_simp; ring
  have Gx0 : Gx6 x ≠ 0 := by
    rw [Gx6]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0))
      (pow_ne_zero _ (no_cube4 x))
  have hq : x₃ * Gab6 a b = Fab6 a b := by
    have : (x₃ * Gab6 a b : ℚ) = Fab6 a b := by
      rw [hGab, hFab, hx6']; field_simp
    exact_mod_cast this
  have key := triple_height6 hb cop hq
  -- convert to `ℕ`
  have e1 : (H x : ℤ) = max |a| b := by
    rw [ha, hb']; unfold H; push_cast; rfl
  have e2 : (H x₃ : ℤ) = max |x₃.num| x₃.den := by
    unfold H; push_cast; rfl
  have C0 : (0 : ℤ) ≤ C6 := by rw [C6]; norm_num
  have : ((H x ^ 9 : ℕ) : ℤ) ≤ ((C6.toNat * H x₃ : ℕ) : ℤ) := by
    push_cast
    rw [e1, e2, Int.toNat_of_nonneg C0]
    exact key
  exact_mod_cast this

/- ## Descent -/

/-- **The naive height has descent on `E₆` over the 27 representatives.** -/
theorem heightDescent3 :
    ∃ B₀ : ℕ, ∀ R : E6.Point, ∀ Q ∈ reps3, hx6 R ≤ max (hx6 (Q + (3 : ℕ) • R)) B₀ := by
  choose Ctr hCtr using trans_bound3
  set Csum := ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, ∑ t ∈ Finset.range 3,
    Ctr (-(i • P1 + j • P2 + t • T6)) with hCsum
  set B₀ := C6.toNat * Csum + 1 with hB₀
  refine ⟨B₀, fun R Q hQ => ?_⟩
  obtain ⟨i, j, t, hi, hj, ht, rfl⟩ := hQ
  set Q := i • P1 + j • P2 + t • T6
  by_cases h3 : (3 : ℕ) • R = 0
  · rw [torsion3_height R h3]
    exact le_max_of_le_right (by omega)
  set P := Q + (3 : ℕ) • R
  have e3 : (3 : ℕ) • R = P + -Q := by simp [P]
  have hP : P + -Q ≠ 0 := by rw [← e3]; exact h3
  have hC : Ctr (-Q) ≤ Csum := by
    have i1 := Finset.single_le_sum (f := fun t : ℕ => Ctr (-(i • P1 + j • P2 + t • T6)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
    have i2 := Finset.single_le_sum
      (f := fun j : ℕ => ∑ t ∈ Finset.range 3, Ctr (-(i • P1 + j • P2 + t • T6)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    have i3 := Finset.single_le_sum
      (f := fun i : ℕ => ∑ j ∈ Finset.range 3, ∑ t ∈ Finset.range 3,
        Ctr (-(i • P1 + j • P2 + t • T6)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    exact i1.trans (i2.trans i3)
  have chain : hx6 R ^ 9 ≤ B₀ * hx6 P ^ 6 := by
    calc hx6 R ^ 9 ≤ C6.toNat * hx6 ((3 : ℕ) • R) := triple_bound3 R h3
      _ ≤ C6.toNat * (Ctr (-Q) * hx6 P ^ 6) := by
          rw [e3]; exact Nat.mul_le_mul_left _ (hCtr (-Q) P hP)
      _ ≤ B₀ * hx6 P ^ 6 := by
          rw [← mul_assoc, hB₀]
          exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hC).trans (Nat.le_succ _))
  rcases le_or_gt (hx6 R) (hx6 P) with hle | hlt
  · exact le_max_of_le_left hle
  · apply le_max_of_le_right
    have h1 := one_le_hx3 R
    have : hx6 R ^ 6 * hx6 R ^ 3 ≤ hx6 R ^ 6 * B₀ := by
      calc hx6 R ^ 6 * hx6 R ^ 3 = hx6 R ^ 9 := by ring
        _ ≤ B₀ * hx6 P ^ 6 := chain
        _ ≤ B₀ * hx6 R ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le 6)
        _ = hx6 R ^ 6 * B₀ := by ring
    have h3' : hx6 R ^ 3 ≤ B₀ := Nat.le_of_mul_le_mul_left this (by positivity)
    calc hx6 R ≤ hx6 R ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ B₀ := h3'

/-- **Weak 3-generation implies `FiniteIndex1406`.** -/
theorem finiteIndex_of_weak3 (hW : Weak3_1406) : FiniteIndex1406 :=
  finiteIndex_of_weak3_height hW hx3_finite heightDescent3

end OMA.SemiMagicCubes.ExclusiveDiagonal1406Height

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Height.triple_bound3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Height.heightDescent3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Height.finiteIndex_of_weak3
