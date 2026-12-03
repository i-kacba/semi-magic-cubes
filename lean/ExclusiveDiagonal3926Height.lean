import ExclusiveDiagonal3926HeightArith
import ExclusiveDiagonal3926Sieve

/-! # Weak 3-generation gives `FiniteIndex3926`

On `E₃ : y² = x³ + 246615616` with `P₁, P₂, T` of `ExclusiveDiagonal3926Sieve`:

* `finiteIndex_of_height`: the descent argument, in any abelian group. Suppose
  `A = reps + 3A` for a set `reps` inside a subgroup `S`, and `h : A → ℕ` has finite sublevel
  sets with `h(R) ≤ max(h(Q + 3R), B₀)` for `Q ∈ reps`. Then every element has a positive
  multiple in `S`. Iterating `P = Q + 3R` gives a sequence of bounded height, hence a repetition,
  and telescoping finishes. This is `ExclusiveDiagonalHeightDescent.finiteIndex_of_descent`
  without the curve.
* `hx3_finite`, `trans_bound3`, `triple_bound3`, `heightDescent3`: the naive height
  `hx₃(P) = H(x(P))` has finite sublevel sets and descends over the 27 representatives
  `iP₁ + jP₂ + tT` (`i, j, t < 3`). The tripling bound is `ExclusiveDiagonal3926HeightArith.triple_height3`.
* `finiteIndex_of_weak3`: `Weak3_3926` (`E₃(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E₃(ℚ)`) implies
  `FiniteIndex3926`.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926Height

open WeierstrassCurve ExclusiveDiagonal3926Sieve ExclusiveDiagonal3926HeightArith
open ExclusiveDiagonalMW (curve curve_a₁ curve_a₂ curve_a₃ curve_a₄ curve_a₆ nsmul_mod3)
open ExclusiveDiagonalReduction (negY_c addX_c addY_c)
open ExclusiveDiagonalHeight (H one_le_H H_add H_sub H_div H_sq H_pow H_natCast)

/- ## The descent argument in an abelian group -/

/-- **Finite index from weak 3-generation and a height with descent.** -/
theorem finiteIndex_of_height {A : Type*} [AddCommGroup A] (S : AddSubgroup A) (reps : Set A)
    (hreps : reps ⊆ S) (hW : ∀ P : A, ∃ Q ∈ reps, ∃ R : A, P = Q + (3 : ℕ) • R) (h : A → ℕ)
    (hfin : ∀ B : ℕ, {P : A | h P ≤ B}.Finite)
    (hdes : ∃ B₀ : ℕ, ∀ R : A, ∀ Q ∈ reps, h R ≤ max (h (Q + (3 : ℕ) • R)) B₀) (P₀ : A) :
    ∃ m : ℕ, 0 < m ∧ m • P₀ ∈ S := by
  obtain ⟨B₀, hB₀⟩ := hdes
  have hstep : ∀ P : A, ∃ R : A, P - (3 : ℕ) • R ∈ S ∧ h R ≤ max (h P) B₀ := by
    intro P
    obtain ⟨Q, hQ, R, hP⟩ := hW P
    refine ⟨R, by rw [hP, add_sub_cancel_right]; exact hreps hQ, ?_⟩
    rw [hP]; exact hB₀ R Q hQ
  choose step hstepA hsteph using hstep
  let seq : ℕ → A := fun k => step^[k] P₀
  have seq_succ : ∀ k, seq (k + 1) = step (seq k) := fun k =>
    Function.iterate_succ_apply' step k P₀
  have bound : ∀ k, h (seq k) ≤ max (h P₀) B₀ := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      rw [seq_succ]
      exact (hsteph _).trans (max_le ih (le_max_right _ _))
  obtain ⟨i, j, hij, hseq⟩ := (hfin (max (h P₀) B₀)).exists_lt_map_eq_of_forall_mem
    (f := seq) bound
  have tele : ∀ a n : ℕ, seq a - (3 ^ n : ℕ) • seq (a + n) ∈ S := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : seq a - (3 ^ (n + 1) : ℕ) • seq (a + (n + 1)) =
          (seq a - (3 ^ n : ℕ) • seq (a + n)) +
            (3 ^ n : ℕ) • (seq (a + n) - (3 : ℕ) • seq (a + n + 1)) := by
        rw [nsmul_sub, smul_smul, ← pow_succ, ← add_assoc]
        abel
      rw [e]
      refine add_mem ih (nsmul_mem ?_ _)
      rw [seq_succ]
      exact hstepA _
  set b := j - i with hb
  have hb1 : 1 ≤ b := by omega
  have hcyc : (3 ^ b - 1 : ℕ) • seq i ∈ S := by
    have := tele i b
    rw [show i + b = j by omega, ← hseq] at this
    have e : (3 ^ b - 1 : ℕ) • seq i = -(seq i - (3 ^ b : ℕ) • seq i) := by
      have h1 : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
      rw [neg_sub, eq_sub_iff_add_eq, ← succ_nsmul, Nat.sub_add_cancel h1]
    rw [e]; exact neg_mem this
  have hpre : P₀ - (3 ^ i : ℕ) • seq i ∈ S := by
    have := tele 0 i
    simpa [seq] using this
  set m := 3 ^ b - 1 with hm
  have hmpos : 0 < m := by
    have : 3 ≤ 3 ^ b := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb1
    omega
  have hmem : m • P₀ ∈ S := by
    have e : m • P₀ = m • (P₀ - (3 ^ i : ℕ) • seq i) + (3 ^ i : ℕ) • (m • seq i) := by
      rw [nsmul_sub, smul_smul, smul_smul, mul_comm]
      abel
    rw [e]
    exact add_mem (nsmul_mem hpre _) (nsmul_mem hcyc _)
  exact ⟨m, hmpos, hmem⟩

/- ## Weak 3-generation on `E₃` -/

/-- **Weak 3-generation**: `E₃(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E₃(ℚ)`. -/
def Weak3_3926 : Prop :=
  ∀ P : E3.Point, ∃ i j : ℤ, ∃ t : ℕ, ∃ R : E3.Point, P = i • P1 + j • P2 + t • T3 + (3 : ℕ) • R

/-- The subgroup `ℤP₁ + ℤP₂ + ℤT`. -/
def span3 : AddSubgroup E3.Point where
  carrier := {Q | ∃ i j k : ℤ, Q = i • P1 + j • P2 + k • T3}
  add_mem' := by
    rintro _ _ ⟨i, j, k, rfl⟩ ⟨i', j', k', rfl⟩
    exact ⟨i + i', j + j', k + k', by simp only [add_zsmul]; abel⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨i, j, k, rfl⟩
    exact ⟨-i, -j, -k, by simp only [neg_zsmul]; abel⟩

theorem mem_span3 {Q : E3.Point} : Q ∈ span3 ↔ ∃ i j k : ℤ, Q = i • P1 + j • P2 + k • T3 :=
  Iff.rfl

/-- The 27 representatives `iP₁ + jP₂ + tT`, `i, j, t < 3`. -/
def reps3 : Set E3.Point :=
  {Q | ∃ i j t : ℕ, i < 3 ∧ j < 3 ∧ t < 3 ∧ Q = i • P1 + j • P2 + t • T3}

theorem reps3_sub : reps3 ⊆ span3 := by
  rintro _ ⟨i, j, t, -, -, -, rfl⟩
  exact ⟨i, j, t, by simp only [natCast_zsmul]⟩

theorem weak3_reps3 (hW : Weak3_3926) (P : E3.Point) :
    ∃ Q ∈ reps3, ∃ R : E3.Point, P = Q + (3 : ℕ) • R := by
  obtain ⟨i, j, t, R, hP⟩ := hW P
  refine ⟨(i % ((3 : ℕ) : ℤ)).toNat • P1 + (j % ((3 : ℕ) : ℤ)).toNat • P2 + (t % 3) • T3,
    ⟨_, _, _, by omega, by omega, Nat.mod_lt _ (by norm_num), rfl⟩,
    R + (i / ((3 : ℕ) : ℤ)) • P1 + (j / ((3 : ℕ) : ℤ)) • P2 + (t / 3) • T3, ?_⟩
  have ht : t • T3 = (t % 3) • T3 + (3 : ℕ) • ((t / 3) • T3) := by
    rw [smul_smul, ← add_nsmul, Nat.mod_add_div]
  rw [hP, split_zsmul (p := 3) (by norm_num) i P1, split_zsmul (p := 3) (by norm_num) j P2, ht]
  simp only [nsmul_add]
  abel

theorem zsmul_T3_nat (k : ℤ) : k • T3 = ((k % 3).toNat : ℕ) • T3 := by
  have h3 : (3 : ℤ) • T3 = 0 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul, three_T3]
  have e : k = k % 3 + 3 * (k / 3) := by omega
  have e3 : (3 * (k / 3)) • T3 = 0 := by rw [mul_comm, ← smul_smul, h3, zsmul_zero]
  conv_lhs => rw [e, add_zsmul, e3, add_zero]
  rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg k (by norm_num))]

/-- `FiniteIndex3926` from `Weak3_3926` and any height with descent over `reps3`. -/
theorem finiteIndex_of_weak3_height (hW : Weak3_3926) {h : E3.Point → ℕ}
    (hfin : ∀ B : ℕ, {P : E3.Point | h P ≤ B}.Finite)
    (hdes : ∃ B₀ : ℕ, ∀ R : E3.Point, ∀ Q ∈ reps3, h R ≤ max (h (Q + (3 : ℕ) • R)) B₀) :
    FiniteIndex3926 := by
  intro P
  obtain ⟨m, hm, hmem⟩ :=
    finiteIndex_of_height span3 reps3 reps3_sub (weak3_reps3 hW) h hfin hdes P
  obtain ⟨i, j, k, hk⟩ := mem_span3.mp hmem
  exact ⟨m, hm, i, j, (k % 3).toNat, by rw [hk, zsmul_T3_nat]⟩

/- ## The naive height on `E₃` -/

/-- The height of a point. -/
def hx3 : E3.Point → ℕ
  | .zero => 1
  | .some x _ _ => H x

theorem one_le_hx3 (P : E3.Point) : 1 ≤ hx3 P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact le_rfl
  · exact one_le_H x

theorem no_two_torsion3 (x : ℚ) : x ^ 3 + 246615616 ≠ 0 := fun h =>
  no_cube (x := x) (Or.inl rfl) (by linear_combination h)

theorem no_cube4 (x : ℚ) : x ^ 3 + 4 * 246615616 ≠ 0 := fun h =>
  no_cube (x := x) (Or.inr rfl) (by linear_combination h)

theorem y_ne_zero3 {x y : ℚ} (h : E3.Nonsingular x y) : y ≠ 0 := by
  rintro rfl
  apply no_two_torsion3 x
  have := eqn3 h
  linear_combination -this

/- ## Finiteness -/

private def code : E3.Point → Option (ℤ × ℕ × Bool)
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
      have e1 := eqn3 h
      have e2 := eqn3 h'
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

theorem hx3_finite (B : ℕ) : {P : E3.Point | hx3 P ≤ B}.Finite := by
  let S : Set (Option (ℤ × ℕ × Bool)) :=
    insert none (Option.some '' (Set.Icc (-(B : ℤ)) B ×ˢ Set.Iic B ×ˢ Set.univ))
  have hS : S.Finite :=
    ((Set.finite_Icc _ _).prod ((Set.finite_Iic _).prod Set.finite_univ)).image _ |>.insert none
  refine (hS.preimage code_inj.injOn).subset ?_
  rintro (_ | ⟨x, y, h⟩) hP
  · exact Set.mem_insert _ _
  · simp only [Set.mem_ofPred_eq, hx3, H] at hP
    refine Set.mem_insert_of_mem _ ⟨(x.num, x.den, decide (0 ≤ y)), ⟨?_, ?_, trivial⟩, rfl⟩
    · have := le_of_max_le_left hP
      constructor <;> omega
    · exact le_of_max_le_right hP

/- ## Translation by a fixed point -/

theorem H_y3 {x y : ℚ} (h : y ^ 2 = x ^ 3 + 246615616) : H y ^ 2 ≤ 493231232 * H x ^ 3 := by
  rw [← H_sq, h]
  calc H (x ^ 3 + 246615616) ≤ 2 * H (x ^ 3) * H 246615616 := H_add _ _
    _ ≤ 2 * H x ^ 3 * 246615616 := by
        rw [show (246615616 : ℚ) = ((246615616 : ℕ) : ℚ) by norm_num,
          H_natCast 246615616 (by norm_num)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (H_pow x 3))
    _ = 493231232 * H x ^ 3 := by ring

/-- The chord bound: `H(x(S + Q)) ≤ C · H(x(S))⁶` for `x(S) ≠ x(Q)`. -/
theorem chord_bound3 {x y x₀ y₀ : ℚ} (h : y ^ 2 = x ^ 3 + 246615616) :
    H (((y - y₀) / (x - x₀)) ^ 2 - x - x₀) ≤
      (4 * (16 * 493231232 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀) * H x ^ 6 := by
  have hy := H_y3 h
  have hL : H ((y - y₀) / (x - x₀)) ≤ (2 * H y * H y₀) * (2 * H x * H x₀) :=
    (H_div _ _).trans (Nat.mul_le_mul (H_sub _ _) (H_sub _ _))
  have hL2 : H (((y - y₀) / (x - x₀)) ^ 2) ≤
      16 * 493231232 * H y₀ ^ 2 * H x₀ ^ 2 * H x ^ 5 := by
    rw [H_sq]
    calc H ((y - y₀) / (x - x₀)) ^ 2 ≤ ((2 * H y * H y₀) * (2 * H x * H x₀)) ^ 2 :=
          Nat.pow_le_pow_left hL 2
      _ = 16 * H y ^ 2 * H y₀ ^ 2 * H x ^ 2 * H x₀ ^ 2 := by ring
      _ ≤ 16 * (493231232 * H x ^ 3) * H y₀ ^ 2 * H x ^ 2 * H x₀ ^ 2 := by gcongr
      _ = 16 * 493231232 * H y₀ ^ 2 * H x₀ ^ 2 * H x ^ 5 := by ring
  calc H (((y - y₀) / (x - x₀)) ^ 2 - x - x₀)
      ≤ 2 * H (((y - y₀) / (x - x₀)) ^ 2 - x) * H x₀ := H_sub _ _
    _ ≤ 2 * (2 * H (((y - y₀) / (x - x₀)) ^ 2) * H x) * H x₀ := by gcongr; exact H_sub _ _
    _ ≤ 2 * (2 * (16 * 493231232 * H y₀ ^ 2 * H x₀ ^ 2 * H x ^ 5) * H x) * H x₀ := by gcongr
    _ = (4 * (16 * 493231232 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀) * H x ^ 6 := by ring

/-- **Translation.** For every fixed `Q` there is `C` with `hx₃ (S + Q) ≤ C · hx₃(S)⁶`. -/
theorem trans_bound3 (Q : E3.Point) :
    ∃ C : ℕ, ∀ S : E3.Point, S + Q ≠ 0 → hx3 (S + Q) ≤ C * hx3 S ^ 6 := by
  rcases Q with _ | ⟨x₀, y₀, h₀⟩
  · refine ⟨1, fun S _ => ?_⟩
    rw [← Affine.Point.zero_def, add_zero, one_mul]
    exact le_self_pow₀ (by exact_mod_cast one_le_hx3 S) (by norm_num)
  · set Q : E3.Point := .some x₀ y₀ h₀
    refine ⟨max (hx3 Q) (max (hx3 (Q + Q)) (4 * (16 * 493231232 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀)),
      fun S hS => ?_⟩
    have h6 : 1 ≤ hx3 S ^ 6 := Nat.one_le_pow _ _ (one_le_hx3 S)
    rcases S with _ | ⟨x, y, h⟩
    · rw [← Affine.Point.zero_def, zero_add]
      calc hx3 Q ≤ max (hx3 Q) _ := le_max_left _ _
        _ ≤ _ := Nat.le_mul_of_pos_right _ h6
    · by_cases hx0 : x = x₀
      · subst hx0
        have hy : y = y₀ ∨ y = -y₀ := by
          have e1 := eqn3 h
          have e2 := eqn3 h₀
          have : (y - y₀) * (y + y₀) = 0 := by linear_combination e1 - e2
          rcases mul_eq_zero.mp this with h0 | h0
          · left; linear_combination h0
          · right; linear_combination h0
        rcases hy with rfl | rfl
        · calc hx3 (Affine.Point.some x y h + Q) = hx3 (Q + Q) := rfl
            _ ≤ max (hx3 Q) (max (hx3 (Q + Q)) _) := le_max_of_le_right (le_max_left _ _)
            _ ≤ _ := Nat.le_mul_of_pos_right _ h6
        · exact absurd (Affine.Point.add_of_Y_eq rfl (by rw [negY_c])) hS
      · rw [Affine.Point.add_some (fun e => hx0 e.1)]
        simp only [hx3]
        rw [addX_c, Affine.slope_of_X_ne hx0]
        calc H (((y - y₀) / (x - x₀)) ^ 2 - x - x₀)
            ≤ (4 * (16 * 493231232 * H y₀ ^ 2 * H x₀ ^ 2) * H x₀) * H x ^ 6 :=
              chord_bound3 (eqn3 h)
          _ ≤ _ := Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_right _ _))

/- ## Tripling -/

def Fx3 (x : ℚ) : ℚ := x ^ 9 - 96 * 246615616 * x ^ 6 + 48 * 246615616 ^ 2 * x ^ 3 +
  64 * 246615616 ^ 3
def Gx3 (x : ℚ) : ℚ := 9 * x ^ 2 * (x ^ 3 + 4 * 246615616) ^ 2

/-- The closed form of `3R` for a point with `x ≠ 0`. -/
theorem triple_some3 {x y : ℚ} (h : E3.Nonsingular x y) (hx0 : x ≠ 0) :
    ∃ (x₃ y₃ : ℚ) (h₃ : E3.Nonsingular x₃ y₃), (3 : ℕ) • (Affine.Point.some x y h) =
      Affine.Point.some x₃ y₃ h₃ ∧ x₃ = Fx3 x / Gx3 x := by
  have e := eqn3 h
  have y0 := y_ne_zero3 h
  have d0 := no_two_torsion3 x
  have d4 := no_cube4 x
  have hne : ¬ (x = x ∧ y = E3.negY x y) := by
    rintro ⟨-, h'⟩; rw [negY_c] at h'; apply y0; linear_combination h' / 2
  set L := E3.slope x x y y with hLdef
  have hL : L = 3 * x ^ 2 / (2 * y) := by
    rw [hLdef, Affine.slope_of_Y_ne rfl (fun h' => hne ⟨rfl, h'⟩)]
    simp only [negY_c, curve_a₁, curve_a₂, curve_a₄]
    ring
  have hL2 : L ^ 2 = 9 * x ^ 4 / (4 * (x ^ 3 + 246615616)) := by
    rw [hL, div_pow, mul_pow, ← e]; ring
  have hLy : L * y = 3 * x ^ 2 / 2 := by rw [hL]; field_simp
  set x₂ := E3.addX x x L with hx2def
  set y₂ := E3.addY x x y L with hy2def
  have hx2 : x₂ = 9 * x ^ 4 / (4 * (x ^ 3 + 246615616)) - 2 * x := by
    rw [hx2def, addX_c, hL2]; ring
  have hy2 : y₂ = -(L * (x₂ - x) + y) := by
    simp only [hy2def, hx2def, addY_c, addX_c]
  have hδ : x₂ - x = -3 * x * (x ^ 3 + 4 * 246615616) / (4 * (x ^ 3 + 246615616)) := by
    rw [hx2]; field_simp; ring
  have δ0 : x₂ - x ≠ 0 := by
    rw [hδ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx0) d4)
      (mul_ne_zero (by norm_num) d0)
  have h2 : (2 : ℕ) • (Affine.Point.some x y h : E3.Point) =
      Affine.Point.some x₂ y₂ (Affine.nonsingular_add h h hne) := by
    rw [two_nsmul, Affine.Point.add_some hne]
  have hne2 : ¬ (x₂ = x ∧ y₂ = E3.negY x y) := fun e' => δ0 (sub_eq_zero.mpr e'.1)
  set L' := E3.slope x₂ x y₂ y with hL'def
  have hL' : L' = -L - 2 * y / (x₂ - x) := by
    rw [hL'def, Affine.slope_of_X_ne (fun e' => δ0 (sub_eq_zero.mpr e')), hy2]
    field_simp
    ring
  have hL'2 : L' ^ 2 = 9 * x ^ 4 / (4 * (x ^ 3 + 246615616)) + 4 * (3 * x ^ 2 / 2) / (x₂ - x) +
      4 * (x ^ 3 + 246615616) / (x₂ - x) ^ 2 := by
    rw [hL', ← hL2, ← hLy, ← e]
    field_simp
    ring
  refine ⟨E3.addX x₂ x L', E3.addY x₂ x y₂ L',
    Affine.nonsingular_add (Affine.nonsingular_add h h hne) h hne2, ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, h2, Affine.Point.add_some hne2]
  · rw [addX_c, hL'2, hδ, hx2, Fx3, Gx3]
    field_simp
    ring

/-- Points killed by 3 have height 1. -/
theorem torsion3_height (R : E3.Point) (h3 : (3 : ℕ) • R = 0) : hx3 R = 1 := by
  rcases R with _ | ⟨x, y, h⟩
  · rfl
  · by_cases hx0 : x = 0
    · simp [hx3, H, hx0]
    · obtain ⟨x₃, y₃, h₃, e3, -⟩ := triple_some3 h hx0
      rw [e3] at h3
      exact absurd h3 (Affine.Point.some_ne_zero _)

/-- **Tripling.** `hx₃(R)⁹ ≤ C₃ · hx₃(3R)` whenever `3R ≠ 0`. -/
theorem triple_bound3 (R : E3.Point) (h3 : (3 : ℕ) • R ≠ 0) :
    hx3 R ^ 9 ≤ C3.toNat * hx3 ((3 : ℕ) • R) := by
  rcases R with _ | ⟨x, y, h⟩
  · exact absurd (by rw [← Affine.Point.zero_def, nsmul_zero]) h3
  by_cases hx0 : x = 0
  · exfalso
    apply h3
    have e := eqn3 h
    subst hx0
    have hy : y = 15704 ∨ y = -15704 := by
      have : (y - 15704) * (y + 15704) = 0 := by linear_combination e
      rcases mul_eq_zero.mp this with h0 | h0
      · left; linear_combination h0
      · right; linear_combination h0
    rcases hy with rfl | rfl
    · exact three_T3
    · have : (Affine.Point.some 0 (-15704) h : E3.Point) = -T3 := by
        rw [T3, Affine.Point.neg_some]; congr 1; rw [negY_c]
      rw [this]; simp [three_T3]
  obtain ⟨x₃, y₃, h₃, e3, hx3'⟩ := triple_some3 h hx0
  rw [e3]
  simp only [hx3]
  -- integral data
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = x.num := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℤ, b = x.den := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hb']; exact_mod_cast x.den_pos
  have cop : IsCoprime a b := by
    rw [ha, hb']
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_eq_natAbs]; simpa using x.reduced)
  have hxab : x = a / b := by rw [ha, hb']; exact (Rat.num_div_den x).symm
  have bq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hFab : ((Fab3 a b : ℤ) : ℚ) = (b : ℚ) ^ 9 * Fx3 x := by
    rw [hxab, Fx3, Fab3]; push_cast; field_simp; ring
  have hGab : ((Gab3 a b : ℤ) : ℚ) = (b : ℚ) ^ 9 * Gx3 x := by
    rw [hxab, Gx3, Gab3]; push_cast; field_simp; ring
  have Gx0 : Gx3 x ≠ 0 := by
    rw [Gx3]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0))
      (pow_ne_zero _ (no_cube4 x))
  have hq : x₃ * Gab3 a b = Fab3 a b := by
    have : (x₃ * Gab3 a b : ℚ) = Fab3 a b := by
      rw [hGab, hFab, hx3']; field_simp
    exact_mod_cast this
  have key := triple_height3 hb cop hq
  -- convert to `ℕ`
  have e1 : (H x : ℤ) = max |a| b := by
    rw [ha, hb']; unfold H; push_cast; rfl
  have e2 : (H x₃ : ℤ) = max |x₃.num| x₃.den := by
    unfold H; push_cast; rfl
  have C0 : (0 : ℤ) ≤ C3 := by rw [C3]; norm_num
  have : ((H x ^ 9 : ℕ) : ℤ) ≤ ((C3.toNat * H x₃ : ℕ) : ℤ) := by
    push_cast
    rw [e1, e2, Int.toNat_of_nonneg C0]
    exact key
  exact_mod_cast this

/- ## Descent -/

/-- **The naive height has descent on `E₃` over the 27 representatives.** -/
theorem heightDescent3 :
    ∃ B₀ : ℕ, ∀ R : E3.Point, ∀ Q ∈ reps3, hx3 R ≤ max (hx3 (Q + (3 : ℕ) • R)) B₀ := by
  choose Ctr hCtr using trans_bound3
  set Csum := ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, ∑ t ∈ Finset.range 3,
    Ctr (-(i • P1 + j • P2 + t • T3)) with hCsum
  set B₀ := C3.toNat * Csum + 1 with hB₀
  refine ⟨B₀, fun R Q hQ => ?_⟩
  obtain ⟨i, j, t, hi, hj, ht, rfl⟩ := hQ
  set Q := i • P1 + j • P2 + t • T3
  by_cases h3 : (3 : ℕ) • R = 0
  · rw [torsion3_height R h3]
    exact le_max_of_le_right (by omega)
  set P := Q + (3 : ℕ) • R
  have e3 : (3 : ℕ) • R = P + -Q := by simp [P]
  have hP : P + -Q ≠ 0 := by rw [← e3]; exact h3
  have hC : Ctr (-Q) ≤ Csum := by
    have i1 := Finset.single_le_sum (f := fun t : ℕ => Ctr (-(i • P1 + j • P2 + t • T3)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
    have i2 := Finset.single_le_sum
      (f := fun j : ℕ => ∑ t ∈ Finset.range 3, Ctr (-(i • P1 + j • P2 + t • T3)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    have i3 := Finset.single_le_sum
      (f := fun i : ℕ => ∑ j ∈ Finset.range 3, ∑ t ∈ Finset.range 3,
        Ctr (-(i • P1 + j • P2 + t • T3)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    exact i1.trans (i2.trans i3)
  have chain : hx3 R ^ 9 ≤ B₀ * hx3 P ^ 6 := by
    calc hx3 R ^ 9 ≤ C3.toNat * hx3 ((3 : ℕ) • R) := triple_bound3 R h3
      _ ≤ C3.toNat * (Ctr (-Q) * hx3 P ^ 6) := by
          rw [e3]; exact Nat.mul_le_mul_left _ (hCtr (-Q) P hP)
      _ ≤ B₀ * hx3 P ^ 6 := by
          rw [← mul_assoc, hB₀]
          exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hC).trans (Nat.le_succ _))
  rcases le_or_gt (hx3 R) (hx3 P) with hle | hlt
  · exact le_max_of_le_left hle
  · apply le_max_of_le_right
    have h1 := one_le_hx3 R
    have : hx3 R ^ 6 * hx3 R ^ 3 ≤ hx3 R ^ 6 * B₀ := by
      calc hx3 R ^ 6 * hx3 R ^ 3 = hx3 R ^ 9 := by ring
        _ ≤ B₀ * hx3 P ^ 6 := chain
        _ ≤ B₀ * hx3 R ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le 6)
        _ = hx3 R ^ 6 * B₀ := by ring
    have h3' : hx3 R ^ 3 ≤ B₀ := Nat.le_of_mul_le_mul_left this (by positivity)
    calc hx3 R ≤ hx3 R ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ B₀ := h3'

/-- **Weak 3-generation implies `FiniteIndex3926`.** -/
theorem finiteIndex_of_weak3 (hW : Weak3_3926) : FiniteIndex3926 :=
  finiteIndex_of_weak3_height hW hx3_finite heightDescent3

end OMA.SemiMagicCubes.ExclusiveDiagonal3926Height

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Height.finiteIndex_of_height
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Height.triple_bound3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Height.heightDescent3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Height.finiteIndex_of_weak3
