import Mathlib

/-!
# Tangent lines at a root grid: the three quadratic grids are rigid

This file closes the dependency stated in the README section *Contact with tangent lines*.

Work over a field `K` of characteristic zero and use the additive-grid convention of
`AdditiveGrid.lean`: a grid `g : Fin 3 → Fin 3 → K` is additive when
`g i j + g 0 0 = g i 0 + g 0 j` for all `i j`.

* `tangent_grid_rigidity`: if `b` has nonzero entries and pairwise distinct cubes, and the entrywise
  grids `b³`, `b²a` and `ba²` are additive, then `a = λ b` for one scalar `λ`.
* `X_pow_three_dvd_iff`: the polynomial-coefficient bridge. For the 2-jet `t ↦ b + t a + t² c`, the
  rectangle cubics `(b + t a + t² c)³` taken entrywise vanish modulo `t³` at every rectangle if and
  only if `b³`, `b²a` and `ba² + b²c` are additive grids. Lines are the case `c = 0`.
* `line_contact_rigidity` and `genuine_tangent_line_contact_two`: a line `t ↦ b + t a` with `a` not
  proportional to `b` (a genuine projective line through `[b]`) cannot satisfy all rectangle
  equations modulo `t³`; if it is tangent, some rectangle cubic has contact order exactly two.
* `jet_linearIndependent`: if a 2-jet `b + t a + t² c` satisfies the rectangle equations modulo
  `t³` and `a` is not proportional to `b`, then `b`, `a`, `c` are linearly independent.

The proof follows the README. With `X = b³`, `Y = b²a`, `Z = ba²` every cell lies on the cone
`X Z = Y²`. Writing `u_i` and `v_j` for the row and column offsets, the polar form
`P(u, v) = u_X v_Z + u_Z v_X - 2 u_Y v_Y` of `X Z - Y²` vanishes on every pair `(u_i, v_j)`
(`polar_zero`). As `P` is nondegenerate on `K³` (`2 ≠ 0`), one of the offset pairs is proportional
(`polar_dichotomy`). If the row offsets are proportional, each column consists of three distinct
points on one line in the cone, so the line passes through the vertex direction of each of its
points (`cone_line`), and every cell has the same ratio `Y / X` (`row_case`). The column case is the
transpose. Only distinctness of the cubes in the first row and first column is used.
-/

namespace OMA.SemiMagicCubes.TangentGridRigidity

variable {K : Type*} [Field K]

/-- Rectangle identities `g i j + g 0 0 = g i 0 + g 0 j`, the convention of `AdditiveGrid.lean`
over a field. -/
def IsAdditiveGrid (g : Fin 3 → Fin 3 → K) : Prop :=
  ∀ i j, g i j + g 0 0 = g i 0 + g 0 j

/-! ### The cone `X Z = Y²` -/

/-- Three points `w`, `w + u`, `w + σ u` with `σ ∉ {0, 1}` on the cone `X Z = Y²`: then `u` is
proportional to `w` in the first two coordinates, `X q = Y p`. -/
theorem cone_line {X Y Z p q t σ : K} (h0 : X * Z = Y ^ 2)
    (h1 : (X + p) * (Z + t) = (Y + q) ^ 2)
    (hσ : (X + σ * p) * (Z + σ * t) = (Y + σ * q) ^ 2) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) :
    X * q = Y * p := by
  have hu : σ * (σ - 1) * (p * t - q ^ 2) = 0 := by
    linear_combination hσ - h0 - σ * (h1 - h0)
  have hQ : p * t = q ^ 2 := by
    have := (mul_eq_zero.mp hu).resolve_left (mul_ne_zero hσ0 (sub_ne_zero.mpr hσ1))
    linear_combination this
  have hP : X * t + Z * p - 2 * Y * q = 0 := by
    linear_combination h1 - h0 - hQ
  have hsq : (X * q - Y * p) ^ 2 = 0 := by
    linear_combination X * p * hP - X ^ 2 * hQ - p ^ 2 * h0
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)

/-- The polar form of `X Z - Y²` vanishes on every row offset `u_i = w i 0 - w 0 0` and column
offset `v_j = w 0 j - w 0 0` of an additive grid of points on the cone. -/
theorem polar_zero {X Y Z : Fin 3 → Fin 3 → K} (hQ : ∀ i j, X i j * Z i j = Y i j ^ 2)
    (hX : IsAdditiveGrid X) (hY : IsAdditiveGrid Y) (hZ : IsAdditiveGrid Z) (i j : Fin 3) :
    (X i 0 - X 0 0) * (Z 0 j - Z 0 0) + (Z i 0 - Z 0 0) * (X 0 j - X 0 0) -
      2 * (Y i 0 - Y 0 0) * (Y 0 j - Y 0 0) = 0 := by
  linear_combination hQ i j - X i j * hZ i j - (Z i 0 + Z 0 j - Z 0 0) * hX i j +
    (Y i j + Y i 0 + Y 0 j - Y 0 0) * hY i j - hQ i 0 - hQ 0 j + hQ 0 0

/-- Nondegeneracy of `P(u, v) = u_X v_Z + u_Z v_X - 2 u_Y v_Y` on `K³`: if `u₁, u₂` are both
`P`-orthogonal to `v₁, v₂`, then `u₁, u₂` or `v₁, v₂` are proportional (stated through the
`2 × 2` minors involving the first coordinate). -/
theorem polar_dichotomy (h2 : (2 : K) ≠ 0) {p₁ q₁ t₁ p₂ q₂ t₂ d₁ e₁ f₁ d₂ e₂ f₂ : K}
    (h11 : p₁ * f₁ + t₁ * d₁ - 2 * q₁ * e₁ = 0) (h12 : p₁ * f₂ + t₁ * d₂ - 2 * q₁ * e₂ = 0)
    (h21 : p₂ * f₁ + t₂ * d₁ - 2 * q₂ * e₁ = 0) (h22 : p₂ * f₂ + t₂ * d₂ - 2 * q₂ * e₂ = 0) :
    (p₁ * q₂ = p₂ * q₁ ∧ p₁ * t₂ = p₂ * t₁) ∨ (d₁ * e₂ = d₂ * e₁ ∧ d₁ * f₂ = d₂ * f₁) := by
  -- With `w_k = (f_k, -2 e_k, d_k)` the hypotheses read `u_i · w_k = 0`. Put `c = u₁ × u₂`.
  -- Then `w_k × c = u₁ (u₂ · w_k) - u₂ (u₁ · w_k) = 0`.
  have E1x : (-2 * e₁) * (p₁ * q₂ - q₁ * p₂) - d₁ * (t₁ * p₂ - p₁ * t₂) = 0 := by
    linear_combination p₁ * h21 - p₂ * h11
  have E1y : d₁ * (q₁ * t₂ - t₁ * q₂) - f₁ * (p₁ * q₂ - q₁ * p₂) = 0 := by
    linear_combination q₁ * h21 - q₂ * h11
  have E1z : f₁ * (t₁ * p₂ - p₁ * t₂) - (-2 * e₁) * (q₁ * t₂ - t₁ * q₂) = 0 := by
    linear_combination t₁ * h21 - t₂ * h11
  have E2x : (-2 * e₂) * (p₁ * q₂ - q₁ * p₂) - d₂ * (t₁ * p₂ - p₁ * t₂) = 0 := by
    linear_combination p₁ * h22 - p₂ * h12
  have E2y : d₂ * (q₁ * t₂ - t₁ * q₂) - f₂ * (p₁ * q₂ - q₁ * p₂) = 0 := by
    linear_combination q₁ * h22 - q₂ * h12
  -- Hence `c_k * D_l = 0` for `D = w₁ × w₂`, with `D_x = 2 (d₁ e₂ - d₂ e₁)`, `D_y = d₁ f₂ - d₂ f₁`.
  have yx : (t₁ * p₂ - p₁ * t₂) * (2 * (d₁ * e₂ - d₂ * e₁)) = 0 := by
    linear_combination (-2 * e₂) * E1x - (-2 * e₁) * E2x
  have zx : (p₁ * q₂ - q₁ * p₂) * (2 * (d₁ * e₂ - d₂ * e₁)) = 0 := by
    linear_combination d₂ * E1x - d₁ * E2x
  have zy : (p₁ * q₂ - q₁ * p₂) * (d₁ * f₂ - d₂ * f₁) = 0 := by
    linear_combination d₂ * E1y - d₁ * E2y
  have yy : (t₁ * p₂ - p₁ * t₂) * (d₁ * f₂ - d₂ * f₁) = 0 := by
    linear_combination 2 * e₁ * E2y - f₂ * E1x - d₂ * E1z
  by_cases hc : p₁ * q₂ - q₁ * p₂ = 0 ∧ t₁ * p₂ - p₁ * t₂ = 0
  · exact Or.inl ⟨by linear_combination hc.1, by linear_combination -hc.2⟩
  · have hD : 2 * (d₁ * e₂ - d₂ * e₁) = 0 ∧ d₁ * f₂ - d₂ * f₁ = 0 := by
      rcases not_and_or.mp hc with hz | hy
      · exact ⟨(mul_eq_zero.mp zx).resolve_left hz, (mul_eq_zero.mp zy).resolve_left hz⟩
      · exact ⟨(mul_eq_zero.mp yx).resolve_left hy, (mul_eq_zero.mp yy).resolve_left hy⟩
    have hDx := (mul_eq_zero.mp hD.1).resolve_left h2
    exact Or.inr ⟨by linear_combination hDx, by linear_combination hD.2⟩

/-- Row case: if the row offsets `u₁, u₂` are proportional and the first column has distinct
`X`-entries, every cell satisfies `X i j * u₁_Y = Y i j * u₁_X`. -/
theorem row_case {X Y Z : Fin 3 → Fin 3 → K} (hQ : ∀ i j, X i j * Z i j = Y i j ^ 2)
    (hX : IsAdditiveGrid X) (hY : IsAdditiveGrid Y) (hZ : IsAdditiveGrid Z)
    (h01 : X 0 0 ≠ X 1 0) (h02 : X 0 0 ≠ X 2 0) (h12 : X 1 0 ≠ X 2 0)
    (hq : (X 1 0 - X 0 0) * (Y 2 0 - Y 0 0) = (X 2 0 - X 0 0) * (Y 1 0 - Y 0 0))
    (ht : (X 1 0 - X 0 0) * (Z 2 0 - Z 0 0) = (X 2 0 - X 0 0) * (Z 1 0 - Z 0 0)) :
    ∀ i j, X i j * (Y 1 0 - Y 0 0) = Y i j * (X 1 0 - X 0 0) := by
  have hp : X 1 0 - X 0 0 ≠ 0 := sub_ne_zero.mpr h01.symm
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (X 2 0 - X 0 0) / (X 1 0 - X 0 0) := ⟨_, rfl⟩
  have sp : σ * (X 1 0 - X 0 0) = X 2 0 - X 0 0 := by rw [hσ]; exact div_mul_cancel₀ _ hp
  have sq : σ * (Y 1 0 - Y 0 0) = Y 2 0 - Y 0 0 := by
    rw [hσ, div_mul_eq_mul_div, div_eq_iff hp]; linear_combination -hq
  have st : σ * (Z 1 0 - Z 0 0) = Z 2 0 - Z 0 0 := by
    rw [hσ, div_mul_eq_mul_div, div_eq_iff hp]; linear_combination -ht
  have hσ0 : σ ≠ 0 := by rw [hσ]; exact div_ne_zero (sub_ne_zero.mpr h02.symm) hp
  have hσ1 : σ ≠ 1 := by
    rintro rfl
    exact h12 (by linear_combination sp)
  have base : ∀ j, X 0 j * (Y 1 0 - Y 0 0) = Y 0 j * (X 1 0 - X 0 0) := by
    intro j
    refine cone_line (p := X 1 0 - X 0 0) (q := Y 1 0 - Y 0 0) (t := Z 1 0 - Z 0 0) (σ := σ)
      (hQ 0 j) ?_ ?_ hσ0 hσ1
    · have ex : X 0 j + (X 1 0 - X 0 0) = X 1 j := by linear_combination -(hX 1 j)
      have ey : Y 0 j + (Y 1 0 - Y 0 0) = Y 1 j := by linear_combination -(hY 1 j)
      have ez : Z 0 j + (Z 1 0 - Z 0 0) = Z 1 j := by linear_combination -(hZ 1 j)
      rw [ex, ey, ez]; exact hQ 1 j
    · have ex : X 0 j + (X 2 0 - X 0 0) = X 2 j := by linear_combination -(hX 2 j)
      have ey : Y 0 j + (Y 2 0 - Y 0 0) = Y 2 j := by linear_combination -(hY 2 j)
      have ez : Z 0 j + (Z 2 0 - Z 0 0) = Z 2 j := by linear_combination -(hZ 2 j)
      rw [sp, sq, st, ex, ey, ez]; exact hQ 2 j
  intro i j
  fin_cases i
  · exact base j
  · show X 1 j * (Y 1 0 - Y 0 0) = Y 1 j * (X 1 0 - X 0 0)
    linear_combination base j + (Y 1 0 - Y 0 0) * hX 1 j - (X 1 0 - X 0 0) * hY 1 j
  · show X 2 j * (Y 1 0 - Y 0 0) = Y 2 j * (X 1 0 - X 0 0)
    linear_combination base j + (Y 1 0 - Y 0 0) * hX 2 j - (X 1 0 - X 0 0) * hY 2 j - hq

/-- An additive grid of points on the cone `X Z = Y²` whose first row and first column have
distinct `X`-entries lies on one line through the vertex: `X i j * q = Y i j * p` with `p ≠ 0`. -/
theorem cone_grid_rigidity [CharZero K] {X Y Z : Fin 3 → Fin 3 → K}
    (hQ : ∀ i j, X i j * Z i j = Y i j ^ 2)
    (hX : IsAdditiveGrid X) (hY : IsAdditiveGrid Y) (hZ : IsAdditiveGrid Z)
    (hrow : Function.Injective fun j => X 0 j) (hcol : Function.Injective fun i => X i 0) :
    ∃ p q : K, p ≠ 0 ∧ ∀ i j, X i j * q = Y i j * p := by
  have hc : ∀ i k : Fin 3, i ≠ k → X i 0 ≠ X k 0 := fun i k h e => h (hcol e)
  have hr : ∀ j l : Fin 3, j ≠ l → X 0 j ≠ X 0 l := fun j l h e => h (hrow e)
  rcases polar_dichotomy two_ne_zero (polar_zero hQ hX hY hZ 1 1) (polar_zero hQ hX hY hZ 1 2)
      (polar_zero hQ hX hY hZ 2 1) (polar_zero hQ hX hY hZ 2 2) with ⟨hq, ht⟩ | ⟨hq, ht⟩
  · exact ⟨X 1 0 - X 0 0, Y 1 0 - Y 0 0, sub_ne_zero.mpr (hc 1 0 (by decide)),
      row_case hQ hX hY hZ (hc 0 1 (by decide)) (hc 0 2 (by decide)) (hc 1 2 (by decide)) hq ht⟩
  · have h := row_case (X := fun i j => X j i) (Y := fun i j => Y j i) (Z := fun i j => Z j i)
      (fun i j => hQ j i) (fun i j => (hX j i).trans (add_comm _ _))
      (fun i j => (hY j i).trans (add_comm _ _)) (fun i j => (hZ j i).trans (add_comm _ _))
      (hr 0 1 (by decide)) (hr 0 2 (by decide)) (hr 1 2 (by decide)) hq ht
    exact ⟨X 0 1 - X 0 0, Y 0 1 - Y 0 0, sub_ne_zero.mpr (hr 1 0 (by decide)), fun i j => h j i⟩

/-! ### The root grid -/

/-- **Tangent grid rigidity.** For a `3 × 3` grid `b` of nonzero entries with pairwise distinct
cubes, additivity of the entrywise grids `b³`, `b²a` and `ba²` forces `a = λ b`. -/
theorem tangent_grid_rigidity [CharZero K] {a b : Fin 3 → Fin 3 → K} (hb : ∀ i j, b i j ≠ 0)
    (hcube : Function.Injective2 fun i j => b i j ^ 3)
    (h₀ : IsAdditiveGrid fun i j => b i j ^ 3)
    (h₁ : IsAdditiveGrid fun i j => b i j ^ 2 * a i j)
    (h₂ : IsAdditiveGrid fun i j => b i j * a i j ^ 2) :
    ∃ l : K, ∀ i j, a i j = l * b i j := by
  obtain ⟨p, q, hp, h⟩ := cone_grid_rigidity (X := fun i j => b i j ^ 3)
    (Y := fun i j => b i j ^ 2 * a i j) (Z := fun i j => b i j * a i j ^ 2)
    (fun i j => show b i j ^ 3 * (b i j * a i j ^ 2) = (b i j ^ 2 * a i j) ^ 2 by ring)
    h₀ h₁ h₂ (fun j l e => (@hcube 0 0 j l e).2) (fun i k e => (@hcube i k 0 0 e).1)
  refine ⟨q / p, fun i j => ?_⟩
  have hij : b i j ^ 3 * q = b i j ^ 2 * a i j * p := h i j
  have e : b i j ^ 2 * (b i j * q - a i j * p) = 0 := by linear_combination hij
  have e' := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (hb i j))
  rw [div_mul_eq_mul_div, eq_div_iff hp]
  linear_combination -e'

/-! ### Polynomial-coefficient bridge and contact with lines -/

section Bridge

open Polynomial

/-- The entrywise 2-jet `t ↦ b + t a + t² c` at cell `(i, j)`. -/
noncomputable def jet (b a c : Fin 3 → Fin 3 → K) (i j : Fin 3) : K[X] :=
  C (b i j) + X * C (a i j) + X ^ 2 * C (c i j)

/-- The rectangle cubic of the jet at the rectangle with corners `(0,0), (i,0), (0,j), (i,j)`:
`g i j + g 0 0 - g i 0 - g 0 j` for `g = (b + t a + t² c)³`. Lines are the case `c = 0`. -/
noncomputable def rectanglePoly (b a c : Fin 3 → Fin 3 → K) (i j : Fin 3) : K[X] :=
  jet b a c i j ^ 3 + jet b a c 0 0 ^ 3 - jet b a c i 0 ^ 3 - jet b a c 0 j ^ 3

theorem cube_jet (β α γ : K) : (C β + X * C α + X ^ 2 * C γ) ^ 3 =
    C (β ^ 3) + C (3 * (β ^ 2 * α)) * X + C (3 * (β * α ^ 2 + β ^ 2 * γ)) * X ^ 2 +
      X ^ 3 * (C (α ^ 3 + 6 * β * α * γ) + C (3 * (β * γ ^ 2 + α ^ 2 * γ)) * X +
        C (3 * α * γ ^ 2) * X ^ 2 + C (γ ^ 3) * X ^ 3) := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem coeff_cube_jet_zero (β α γ : K) : ((C β + X * C α + X ^ 2 * C γ) ^ 3).coeff 0 = β ^ 3 := by
  rw [cube_jet]
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X_pow_mul']
  norm_num

theorem coeff_cube_jet_one (β α γ : K) :
    ((C β + X * C α + X ^ 2 * C γ) ^ 3).coeff 1 = 3 * (β ^ 2 * α) := by
  rw [cube_jet]
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X_pow_mul']
  norm_num

theorem coeff_cube_jet_two (β α γ : K) :
    ((C β + X * C α + X ^ 2 * C γ) ^ 3).coeff 2 = 3 * (β * α ^ 2 + β ^ 2 * γ) := by
  rw [cube_jet]
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X_pow_mul']
  norm_num

/-- Pointwise bridge: the rectangle cubic of the jet vanishes modulo `t³` exactly when the
rectangle identities hold for `b³`, `b²a` and `ba² + b²c`. -/
theorem X_pow_three_dvd_rectanglePoly_iff [CharZero K] (b a c : Fin 3 → Fin 3 → K) (i j : Fin 3) :
    X ^ 3 ∣ rectanglePoly b a c i j ↔
      b i j ^ 3 + b 0 0 ^ 3 = b i 0 ^ 3 + b 0 j ^ 3 ∧
      b i j ^ 2 * a i j + b 0 0 ^ 2 * a 0 0 = b i 0 ^ 2 * a i 0 + b 0 j ^ 2 * a 0 j ∧
      b i j * a i j ^ 2 + b i j ^ 2 * c i j + (b 0 0 * a 0 0 ^ 2 + b 0 0 ^ 2 * c 0 0) =
        b i 0 * a i 0 ^ 2 + b i 0 ^ 2 * c i 0 + (b 0 j * a 0 j ^ 2 + b 0 j ^ 2 * c 0 j) := by
  have c0 : (rectanglePoly b a c i j).coeff 0 = b i j ^ 3 + b 0 0 ^ 3 - b i 0 ^ 3 - b 0 j ^ 3 := by
    simp only [rectanglePoly, jet, coeff_add, coeff_sub, coeff_cube_jet_zero]
  have c1 : (rectanglePoly b a c i j).coeff 1 = 3 * (b i j ^ 2 * a i j) +
      3 * (b 0 0 ^ 2 * a 0 0) - 3 * (b i 0 ^ 2 * a i 0) - 3 * (b 0 j ^ 2 * a 0 j) := by
    simp only [rectanglePoly, jet, coeff_add, coeff_sub, coeff_cube_jet_one]
  have c2 : (rectanglePoly b a c i j).coeff 2 =
      3 * (b i j * a i j ^ 2 + b i j ^ 2 * c i j) + 3 * (b 0 0 * a 0 0 ^ 2 + b 0 0 ^ 2 * c 0 0) -
        3 * (b i 0 * a i 0 ^ 2 + b i 0 ^ 2 * c i 0) -
          3 * (b 0 j * a 0 j ^ 2 + b 0 j ^ 2 * c 0 j) := by
    simp only [rectanglePoly, jet, coeff_add, coeff_sub, coeff_cube_jet_two]
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  rw [X_pow_dvd_iff]
  constructor
  · intro h
    have e0 := h 0 (by norm_num)
    have e1 := h 1 (by norm_num)
    have e2 := h 2 (by norm_num)
    rw [c0] at e0
    rw [c1] at e1
    rw [c2] at e2
    have e1' : (3 : K) * (b i j ^ 2 * a i j + b 0 0 ^ 2 * a 0 0 -
        (b i 0 ^ 2 * a i 0 + b 0 j ^ 2 * a 0 j)) = 0 := by linear_combination e1
    have e2' : (3 : K) * (b i j * a i j ^ 2 + b i j ^ 2 * c i j +
        (b 0 0 * a 0 0 ^ 2 + b 0 0 ^ 2 * c 0 0) - (b i 0 * a i 0 ^ 2 + b i 0 ^ 2 * c i 0 +
          (b 0 j * a 0 j ^ 2 + b 0 j ^ 2 * c 0 j))) = 0 := by linear_combination e2
    exact ⟨by linear_combination e0,
      sub_eq_zero.mp ((mul_eq_zero.mp e1').resolve_left h3),
      sub_eq_zero.mp ((mul_eq_zero.mp e2').resolve_left h3)⟩
  · rintro ⟨f0, f1, f2⟩ d hd
    interval_cases d
    · rw [c0]; linear_combination f0
    · rw [c1]; linear_combination 3 * f1
    · rw [c2]; linear_combination 3 * f2

/-- **Polynomial-coefficient bridge.** The 2-jet `t ↦ b + t a + t² c` satisfies every rectangle
equation of the cube grid modulo `t³` if and only if `b³`, `b²a` and `ba² + b²c` are additive. -/
theorem X_pow_three_dvd_iff [CharZero K] {b a c : Fin 3 → Fin 3 → K} :
    (∀ i j, X ^ 3 ∣ rectanglePoly b a c i j) ↔
      IsAdditiveGrid (fun i j => b i j ^ 3) ∧ IsAdditiveGrid (fun i j => b i j ^ 2 * a i j) ∧
        IsAdditiveGrid (fun i j => b i j * a i j ^ 2 + b i j ^ 2 * c i j) := by
  constructor
  · intro h
    exact ⟨fun i j => ((X_pow_three_dvd_rectanglePoly_iff b a c i j).mp (h i j)).1,
      fun i j => ((X_pow_three_dvd_rectanglePoly_iff b a c i j).mp (h i j)).2.1,
      fun i j => ((X_pow_three_dvd_rectanglePoly_iff b a c i j).mp (h i j)).2.2⟩
  · rintro ⟨f0, f1, f2⟩ i j
    exact (X_pow_three_dvd_rectanglePoly_iff b a c i j).mpr ⟨f0 i j, f1 i j, f2 i j⟩

/-- A line `t ↦ b + t a` through a root grid with nonzero entries and distinct cubes that satisfies
all rectangle equations modulo `t³` is not a genuine projective line: `a = λ b`. -/
theorem line_contact_rigidity [CharZero K] {a b : Fin 3 → Fin 3 → K} (hb : ∀ i j, b i j ≠ 0)
    (hcube : Function.Injective2 fun i j => b i j ^ 3)
    (h : ∀ i j, X ^ 3 ∣ rectanglePoly b a 0 i j) : ∃ l : K, ∀ i j, a i j = l * b i j := by
  obtain ⟨h₀, h₁, h₂⟩ := X_pow_three_dvd_iff.mp h
  refine tangent_grid_rigidity hb hcube h₀ h₁ fun i j => ?_
  have := h₂ i j
  simpa using this

/-- At a root grid with nonzero entries and distinct cubes, a genuine projective tangent line
`t ↦ b + t a` (tangent: every rectangle cubic vanishes modulo `t²`; genuine: `a` is not
proportional to `b`) has contact order exactly two with at least one rectangle cubic. -/
theorem genuine_tangent_line_contact_two [CharZero K] {a b : Fin 3 → Fin 3 → K}
    (hb : ∀ i j, b i j ≠ 0) (hcube : Function.Injective2 fun i j => b i j ^ 3)
    (htan : ∀ i j, X ^ 2 ∣ rectanglePoly b a 0 i j)
    (hgen : ¬∃ l : K, ∀ i j, a i j = l * b i j) :
    ∃ i j, X ^ 2 ∣ rectanglePoly b a 0 i j ∧ ¬X ^ 3 ∣ rectanglePoly b a 0 i j := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  exact hgen (line_contact_rigidity hb hcube fun i j => hcon i j (htan i j))

/-- A 2-jet `b + t a + t² c` at such a root grid that satisfies all rectangle equations modulo
`t³`, with `a` not proportional to `b`, has `b`, `a`, `c` linearly independent. -/
theorem jet_linearIndependent [CharZero K] {a b c : Fin 3 → Fin 3 → K} (hb : ∀ i j, b i j ≠ 0)
    (hcube : Function.Injective2 fun i j => b i j ^ 3)
    (h : ∀ i j, X ^ 3 ∣ rectanglePoly b a c i j)
    (hgen : ¬∃ l : K, ∀ i j, a i j = l * b i j) {α β γ : K}
    (hlin : ∀ i j, α * b i j + β * a i j + γ * c i j = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := X_pow_three_dvd_iff.mp h
  have hγ : γ = 0 := by
    by_contra hγ
    refine hgen (tangent_grid_rigidity hb hcube h₀ h₁ fun i j => ?_)
    have H0 : b i j ^ 3 + b 0 0 ^ 3 = b i 0 ^ 3 + b 0 j ^ 3 := h₀ i j
    have H1 : b i j ^ 2 * a i j + b 0 0 ^ 2 * a 0 0 = b i 0 ^ 2 * a i 0 + b 0 j ^ 2 * a 0 j :=
      h₁ i j
    have H2 : b i j * a i j ^ 2 + b i j ^ 2 * c i j + (b 0 0 * a 0 0 ^ 2 + b 0 0 ^ 2 * c 0 0) =
        b i 0 * a i 0 ^ 2 + b i 0 ^ 2 * c i 0 + (b 0 j * a 0 j ^ 2 + b 0 j ^ 2 * c 0 j) := h₂ i j
    have e : γ * (b i j * a i j ^ 2 + b 0 0 * a 0 0 ^ 2 -
        (b i 0 * a i 0 ^ 2 + b 0 j * a 0 j ^ 2)) = 0 := by
      linear_combination γ * H2 + α * H0 + β * H1 - b i j ^ 2 * hlin i j -
        b 0 0 ^ 2 * hlin 0 0 + b i 0 ^ 2 * hlin i 0 + b 0 j ^ 2 * hlin 0 j
    show b i j * a i j ^ 2 + b 0 0 * a 0 0 ^ 2 = b i 0 * a i 0 ^ 2 + b 0 j * a 0 j ^ 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hγ)
  subst hγ
  have hβ : β = 0 := by
    by_contra hβ
    refine hgen ⟨-α / β, fun i j => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hβ]
    linear_combination hlin i j
  subst hβ
  refine ⟨(mul_eq_zero.mp (by linear_combination hlin 0 0 : α * b 0 0 = 0)).resolve_right
    (hb 0 0), rfl, rfl⟩

end Bridge

end OMA.SemiMagicCubes.TangentGridRigidity

#print axioms OMA.SemiMagicCubes.TangentGridRigidity.cone_line
#print axioms OMA.SemiMagicCubes.TangentGridRigidity.polar_zero
#print axioms OMA.SemiMagicCubes.TangentGridRigidity.polar_dichotomy
#print axioms OMA.SemiMagicCubes.TangentGridRigidity.row_case
#print axioms OMA.SemiMagicCubes.TangentGridRigidity.cone_grid_rigidity
#print axioms OMA.SemiMagicCubes.TangentGridRigidity.tangent_grid_rigidity
#print axioms OMA.SemiMagicCubes.TangentGridRigidity.X_pow_three_dvd_rectanglePoly_iff
#print axioms OMA.SemiMagicCubes.TangentGridRigidity.X_pow_three_dvd_iff
#print axioms OMA.SemiMagicCubes.TangentGridRigidity.line_contact_rigidity
#print axioms OMA.SemiMagicCubes.TangentGridRigidity.genuine_tangent_line_contact_two
#print axioms OMA.SemiMagicCubes.TangentGridRigidity.jet_linearIndependent
