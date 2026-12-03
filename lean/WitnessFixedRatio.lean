import Mathlib

/-!
# The fixed-ratio construction of a third column

Statements behind `witness_search_fixed_ratio.py` (see `witness_search.md` §11).  Build from the publication repository with `lake build +WitnessFixedRatio`.

Two columns `x = (x₀, x₁, x₂)` and `y = (y₀, y₁, y₂)` *share both gaps* when
`y₁³ − y₀³ = x₁³ − x₀³` and `y₂³ − y₀³ = x₂³ − x₀³`.  Three pairwise gap-sharing columns form a full
additive 3 × 3 grid of cubes.  Projectively a column lies on the *fixed-ratio cubic*
`K_r : D₁ (Y₂³ − X³) = D₂ (Y₁³ − X³)` of its gaps `D₁ = x₁³ − x₀³`, `D₂ = x₂³ − x₀³`.  A rational
point of `K_r` is a third column exactly when `Y₁³ − X³ = κ³ D₁` for a rational `κ ≠ 0`.

Proved here.

1. `partner_gaps`: for `x = (A, B, C)` the *partner* `(A² − BC, B² − CA, C² − AB)` has gaps
   `N(x)·(B³ − A³)` and `N(x)·(C³ − A³)`, where `N(x) = A³ + B³ + C³ − 3ABC` (a classical identity).
2. `partner_grid`: if `x, y` share both gaps and `N(x) = m³` with `m ≠ 0`, then the partner divided
   by `m` shares both gaps with `x` and `y`.  The three columns form a full additive grid of nine
   rational cubes.
3. `shift_ratio`, `shift_eq_partner`: a shift `x + τ` keeps the gap ratio only for `τ = 0` and for
   `τ = −e₂/e₁`, and the latter shift is the partner divided by `e₁ = A + B + C`.  On `K_r` it is the
   third point of the line through `(1 : 1 : 1)` and `x`.
4. `partner_not_pos`: for positive `A, B, C` and `m³ = N(x)` with `m ≠ 0`, the partner divided by
   `m` has a non-positive entry.  So the partner never completes a positive witness.
5. `span_identity`, `span_third`: in the span of two gap-sharing columns, every column with gaps
   proportional to `(D₁, D₂)` satisfies `s·u·(αs + βu) = 0`.  Besides `x` and `y`, the only
   candidate direction is `(β : −α)`, the chord third point of `K_r`.
6. `diag_tangent`, `diag_chord`: the tangential point and the chord third point on a diagonal
   cubic `αX³ + βY³ + γZ³ = 0` lie on it (the group law used by the search).
7. `gap_point_not_pos`, `tangential_not_pos`: the tangential point of `(1 : 1 : 1)` on `K_r`, which
   is `(−(D₁ + D₂), 2D₁ − D₂, 2D₂ − D₁)`, and the tangential point of a positive column on its own
   `K_r` never have all three entries of one strict sign.
8. `holder_identity`, `chord_not_pos`: the chord third point of two distinct positive points of
   `αX³ + βY³ = γZ³` (`α, β > 0`, the shape of `K_r` up to permuting coordinates) is never
   positive (Hölder's inequality with its equality case).  So a positive third column from the
   group law of `K_r` needs at least two chord steps, for example `P₀ ⊕ P₁ = O * (P₀ * P₁)`.
-/

namespace OMA.WitnessFixedRatio

/- ## 1. The partner of a column -/

/-- `N(A, B, C) = A³ + B³ + C³ − 3ABC`. -/
def normN (A B C : ℚ) : ℚ := A ^ 3 + B ^ 3 + C ^ 3 - 3 * A * B * C

theorem normN_eq (A B C : ℚ) :
    normN A B C = (A + B + C) * ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) / 2 := by
  simp only [normN]
  ring

theorem partner_gaps (A B C : ℚ) :
    (B ^ 2 - C * A) ^ 3 - (A ^ 2 - B * C) ^ 3 = normN A B C * (B ^ 3 - A ^ 3) ∧
      (C ^ 2 - A * B) ^ 3 - (A ^ 2 - B * C) ^ 3 = normN A B C * (C ^ 3 - A ^ 3) := by
  constructor <;> simp only [normN] <;> ring

/-- **Partner completion.**  Two gap-sharing columns and the partner of the first, divided by a
cube root of its norm, are three gap-sharing columns: a full additive grid of nine rational cubes. -/
theorem partner_grid {x0 x1 x2 y0 y1 y2 m : ℚ}
    (hy1 : y1 ^ 3 - y0 ^ 3 = x1 ^ 3 - x0 ^ 3) (hy2 : y2 ^ 3 - y0 ^ 3 = x2 ^ 3 - x0 ^ 3)
    (hm : m ^ 3 = normN x0 x1 x2) (hm0 : m ≠ 0) :
    ((x1 ^ 2 - x2 * x0) / m) ^ 3 - ((x0 ^ 2 - x1 * x2) / m) ^ 3 = x1 ^ 3 - x0 ^ 3 ∧
      ((x2 ^ 2 - x0 * x1) / m) ^ 3 - ((x0 ^ 2 - x1 * x2) / m) ^ 3 = x2 ^ 3 - x0 ^ 3 ∧
      ((x1 ^ 2 - x2 * x0) / m) ^ 3 - ((x0 ^ 2 - x1 * x2) / m) ^ 3 = y1 ^ 3 - y0 ^ 3 ∧
      ((x2 ^ 2 - x0 * x1) / m) ^ 3 - ((x0 ^ 2 - x1 * x2) / m) ^ 3 = y2 ^ 3 - y0 ^ 3 := by
  obtain ⟨g1, g2⟩ := partner_gaps x0 x1 x2
  have hm3 : m ^ 3 ≠ 0 := pow_ne_zero 3 hm0
  have e1 : ((x1 ^ 2 - x2 * x0) / m) ^ 3 - ((x0 ^ 2 - x1 * x2) / m) ^ 3 = x1 ^ 3 - x0 ^ 3 := by
    rw [div_pow, div_pow, ← sub_div, g1, ← hm, mul_div_cancel_left₀ _ hm3]
  have e2 : ((x2 ^ 2 - x0 * x1) / m) ^ 3 - ((x0 ^ 2 - x1 * x2) / m) ^ 3 = x2 ^ 3 - x0 ^ 3 := by
    rw [div_pow, div_pow, ← sub_div, g2, ← hm, mul_div_cancel_left₀ _ hm3]
  exact ⟨e1, e2, e1.trans hy1.symm, e2.trans hy2.symm⟩

/- ## 2. The partner is the gap-ratio shift -/

/-- Shifting a column by `τ` keeps the ratio of its gaps iff `τ = 0` or `τ e₁ + e₂ = 0`
(for pairwise distinct entries). -/
theorem shift_ratio (x0 x1 x2 τ : ℚ) :
    (x2 ^ 3 - x0 ^ 3) * ((x1 + τ) ^ 3 - (x0 + τ) ^ 3) -
        (x1 ^ 3 - x0 ^ 3) * ((x2 + τ) ^ 3 - (x0 + τ) ^ 3) =
      3 * τ * (x1 - x0) * (x2 - x0) * (x2 - x1) *
        (x0 * x1 + x1 * x2 + x2 * x0 + τ * (x0 + x1 + x2)) := by
  ring

theorem shift_eq_partner {x0 x1 x2 : ℚ} (h : x0 + x1 + x2 ≠ 0) :
    x0 + -(x0 * x1 + x1 * x2 + x2 * x0) / (x0 + x1 + x2) = (x0 ^ 2 - x1 * x2) / (x0 + x1 + x2) ∧
      x1 + -(x0 * x1 + x1 * x2 + x2 * x0) / (x0 + x1 + x2) = (x1 ^ 2 - x2 * x0) / (x0 + x1 + x2) ∧
      x2 + -(x0 * x1 + x1 * x2 + x2 * x0) / (x0 + x1 + x2) = (x2 ^ 2 - x0 * x1) / (x0 + x1 + x2) := by
  have ht : -(x0 * x1 + x1 * x2 + x2 * x0) / (x0 + x1 + x2) * (x0 + x1 + x2) =
      -(x0 * x1 + x1 * x2 + x2 * x0) := div_mul_cancel₀ _ h
  refine ⟨?_, ?_, ?_⟩ <;> rw [eq_div_iff h] <;> linear_combination ht

/- ## 3. The partner is never positive -/

/-- **Sign obstruction.**  For positive `A, B, C`, the partner divided by a cube root of `N`
has an entry `≤ 0` (at the position of a smallest entry). -/
theorem partner_not_pos {A B C m : ℚ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hm : m ^ 3 = normN A B C) (hm0 : m ≠ 0) :
    (A ^ 2 - B * C) / m ≤ 0 ∨ (B ^ 2 - C * A) / m ≤ 0 ∨ (C ^ 2 - A * B) / m ≤ 0 := by
  have hN : 0 ≤ normN A B C := by
    rw [normN_eq]
    positivity
  have hmpos : 0 < m := by
    rcases lt_or_gt_of_ne hm0 with h | h
    · have : m ^ 3 < 0 := Odd.pow_neg (by decide) h
      linarith
    · exact h
  have key : (A ≤ B ∧ A ≤ C) ∨ (B ≤ A ∧ B ≤ C) ∨ (C ≤ A ∧ C ≤ B) := by
    rcases le_total A B with h1 | h1 <;> rcases le_total A C with h2 | h2 <;>
      rcases le_total B C with h3 | h3
    all_goals first
      | exact Or.inl ⟨h1, h2⟩
      | exact Or.inr (Or.inl ⟨h1, h3⟩)
      | exact Or.inr (Or.inr ⟨h2, h3⟩)
      | exact Or.inr (Or.inr ⟨h2, le_trans h2 h1⟩)
      | exact Or.inr (Or.inl ⟨h1, le_trans h1 h2⟩)
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have := mul_le_mul h1 h2 hA.le hB.le
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hmpos.le
  · right; left
    have := mul_le_mul h2 h1 hB.le hC.le
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hmpos.le
  · right; right
    have := mul_le_mul h1 h2 hC.le hA.le
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hmpos.le

/- ## 4. Third columns in the span of two columns -/

/-- For `z = s x + u y` with `x, y` sharing both gaps `(D₁, D₂)`:
`D₂ (z₁³ − z₀³) − D₁ (z₂³ − z₀³) = 3su(αs + βu)`. -/
theorem span_identity {x0 x1 x2 y0 y1 y2 : ℚ} (s u : ℚ)
    (hy1 : y1 ^ 3 - y0 ^ 3 = x1 ^ 3 - x0 ^ 3) (hy2 : y2 ^ 3 - y0 ^ 3 = x2 ^ 3 - x0 ^ 3) :
    (x2 ^ 3 - x0 ^ 3) * ((s * x1 + u * y1) ^ 3 - (s * x0 + u * y0) ^ 3) -
        (x1 ^ 3 - x0 ^ 3) * ((s * x2 + u * y2) ^ 3 - (s * x0 + u * y0) ^ 3) =
      3 * s * u *
        (((x2 ^ 3 - x0 ^ 3) * (x1 ^ 2 * y1 - x0 ^ 2 * y0) -
            (x1 ^ 3 - x0 ^ 3) * (x2 ^ 2 * y2 - x0 ^ 2 * y0)) * s +
          ((x2 ^ 3 - x0 ^ 3) * (x1 * y1 ^ 2 - x0 * y0 ^ 2) -
            (x1 ^ 3 - x0 ^ 3) * (x2 * y2 ^ 2 - x0 * y0 ^ 2)) * u) := by
  linear_combination u ^ 3 * ((x2 ^ 3 - x0 ^ 3) * hy1 - (x1 ^ 3 - x0 ^ 3) * hy2)

/-- A column in the span whose gaps are `k·(D₁, D₂)` is `x` (`u = 0`), `y` (`s = 0`) or lies in the
single direction `αs + βu = 0`. -/
theorem span_third {x0 x1 x2 y0 y1 y2 s u k : ℚ}
    (hy1 : y1 ^ 3 - y0 ^ 3 = x1 ^ 3 - x0 ^ 3) (hy2 : y2 ^ 3 - y0 ^ 3 = x2 ^ 3 - x0 ^ 3)
    (hz1 : (s * x1 + u * y1) ^ 3 - (s * x0 + u * y0) ^ 3 = k * (x1 ^ 3 - x0 ^ 3))
    (hz2 : (s * x2 + u * y2) ^ 3 - (s * x0 + u * y0) ^ 3 = k * (x2 ^ 3 - x0 ^ 3)) :
    s * u *
        (((x2 ^ 3 - x0 ^ 3) * (x1 ^ 2 * y1 - x0 ^ 2 * y0) -
            (x1 ^ 3 - x0 ^ 3) * (x2 ^ 2 * y2 - x0 ^ 2 * y0)) * s +
          ((x2 ^ 3 - x0 ^ 3) * (x1 * y1 ^ 2 - x0 * y0 ^ 2) -
            (x1 ^ 3 - x0 ^ 3) * (x2 * y2 ^ 2 - x0 * y0 ^ 2)) * u) = 0 := by
  have h := span_identity s u hy1 hy2
  rw [hz1, hz2] at h
  linear_combination -h / 3

/- ## 5. Group law on a diagonal cubic -/

/-- The tangential point of `(x : y : z)` on `αX³ + βY³ + γZ³ = 0` lies on the curve. -/
theorem diag_tangent {α β γ x y z : ℚ} (h : α * x ^ 3 + β * y ^ 3 + γ * z ^ 3 = 0) :
    α * (x * (β * y ^ 3 - γ * z ^ 3)) ^ 3 + β * (y * (γ * z ^ 3 - α * x ^ 3)) ^ 3 +
      γ * (z * (α * x ^ 3 - β * y ^ 3)) ^ 3 = 0 := by
  linear_combination
    ((α * x ^ 3 - β * y ^ 3) * (β * y ^ 3 - γ * z ^ 3) * (γ * z ^ 3 - α * x ^ 3)) * h

/-- The chord third point `d₂ R − d₁ S` of two points `R, S` of a diagonal cubic lies on it,
with `d₁ = Σ aᵢ Rᵢ² Sᵢ`, `d₂ = Σ aᵢ Sᵢ² Rᵢ`. -/
theorem diag_chord {α β γ r0 r1 r2 s0 s1 s2 : ℚ}
    (hR : α * r0 ^ 3 + β * r1 ^ 3 + γ * r2 ^ 3 = 0) (hS : α * s0 ^ 3 + β * s1 ^ 3 + γ * s2 ^ 3 = 0) :
    α * ((α * s0 ^ 2 * r0 + β * s1 ^ 2 * r1 + γ * s2 ^ 2 * r2) * r0 -
          (α * r0 ^ 2 * s0 + β * r1 ^ 2 * s1 + γ * r2 ^ 2 * s2) * s0) ^ 3 +
      β * ((α * s0 ^ 2 * r0 + β * s1 ^ 2 * r1 + γ * s2 ^ 2 * r2) * r1 -
          (α * r0 ^ 2 * s0 + β * r1 ^ 2 * s1 + γ * r2 ^ 2 * s2) * s1) ^ 3 +
      γ * ((α * s0 ^ 2 * r0 + β * s1 ^ 2 * r1 + γ * s2 ^ 2 * r2) * r2 -
          (α * r0 ^ 2 * s0 + β * r1 ^ 2 * s1 + γ * r2 ^ 2 * s2) * s2) ^ 3 = 0 := by
  linear_combination (α * s0 ^ 2 * r0 + β * s1 ^ 2 * r1 + γ * s2 ^ 2 * r2) ^ 3 * hR -
    (α * r0 ^ 2 * s0 + β * r1 ^ 2 * s1 + γ * r2 ^ 2 * s2) ^ 3 * hS

/- ## 6. Further sign obstructions on `K_r` -/

/-- On `K_r` (coefficients `D₂ − D₁, −D₂, D₁`) the tangential point of `(1 : 1 : 1)` is
`(−(D₁ + D₂), 2D₁ − D₂, 2D₂ − D₁)`; its entries sum to zero, so no rescaling makes it positive. -/
theorem gap_point_not_pos (D1 D2 : ℚ) :
    (1 * (-D2 * 1 ^ 3 - D1 * 1 ^ 3) = -(D1 + D2) ∧ 1 * (D1 * 1 ^ 3 - (D2 - D1) * 1 ^ 3) = 2 * D1 - D2 ∧
        1 * ((D2 - D1) * 1 ^ 3 - -D2 * 1 ^ 3) = 2 * D2 - D1) ∧
      ¬ (0 < -(D1 + D2) ∧ 0 < 2 * D1 - D2 ∧ 0 < 2 * D2 - D1) ∧
      ¬ (-(D1 + D2) < 0 ∧ 2 * D1 - D2 < 0 ∧ 2 * D2 - D1 < 0) := by
  refine ⟨⟨by ring, by ring, by ring⟩, ?_, ?_⟩ <;> rintro ⟨h1, h2, h3⟩ <;> linarith

/-- The tangential point of a column `(x, y, z)` on its own `K_r` is `(x b₀, y b₁, z b₂)` with
brackets summing to zero; for positive `x, y, z` its entries never share one strict sign. -/
theorem tangential_not_pos {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let D1 := y ^ 3 - x ^ 3
    let D2 := z ^ 3 - x ^ 3
    (x * (-D2 * y ^ 3 - D1 * z ^ 3) = x * (x ^ 3 * y ^ 3 + x ^ 3 * z ^ 3 - 2 * y ^ 3 * z ^ 3) ∧
        y * (D1 * z ^ 3 - (D2 - D1) * x ^ 3) = y * (x ^ 3 * y ^ 3 + y ^ 3 * z ^ 3 - 2 * x ^ 3 * z ^ 3) ∧
        z * ((D2 - D1) * x ^ 3 - -D2 * y ^ 3) = z * (x ^ 3 * z ^ 3 + y ^ 3 * z ^ 3 - 2 * x ^ 3 * y ^ 3)) ∧
      ¬ (0 < x * (x ^ 3 * y ^ 3 + x ^ 3 * z ^ 3 - 2 * y ^ 3 * z ^ 3) ∧
          0 < y * (x ^ 3 * y ^ 3 + y ^ 3 * z ^ 3 - 2 * x ^ 3 * z ^ 3) ∧
          0 < z * (x ^ 3 * z ^ 3 + y ^ 3 * z ^ 3 - 2 * x ^ 3 * y ^ 3)) ∧
      ¬ (x * (x ^ 3 * y ^ 3 + x ^ 3 * z ^ 3 - 2 * y ^ 3 * z ^ 3) < 0 ∧
          y * (x ^ 3 * y ^ 3 + y ^ 3 * z ^ 3 - 2 * x ^ 3 * z ^ 3) < 0 ∧
          z * (x ^ 3 * z ^ 3 + y ^ 3 * z ^ 3 - 2 * x ^ 3 * y ^ 3) < 0) := by
  intro D1 D2
  refine ⟨⟨by simp only [D1, D2]; ring, by simp only [D1, D2]; ring, by simp only [D1, D2]; ring⟩, ?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    have b0 := pos_of_mul_pos_right h1 hx.le
    have b1 := pos_of_mul_pos_right h2 hy.le
    have b2 := pos_of_mul_pos_right h3 hz.le
    nlinarith
  · rintro ⟨h1, h2, h3⟩
    have b0 : x ^ 3 * y ^ 3 + x ^ 3 * z ^ 3 - 2 * y ^ 3 * z ^ 3 < 0 := by
      by_contra hb
      have hb' := not_lt.mp hb
      nlinarith
    have b1 : x ^ 3 * y ^ 3 + y ^ 3 * z ^ 3 - 2 * x ^ 3 * z ^ 3 < 0 := by
      by_contra hb
      have hb' := not_lt.mp hb
      nlinarith
    have b2 : x ^ 3 * z ^ 3 + y ^ 3 * z ^ 3 - 2 * x ^ 3 * y ^ 3 < 0 := by
      by_contra hb
      have hb' := not_lt.mp hb
      nlinarith
    nlinarith

/- ## 7. Chords through two positive points never return to the positive arc -/

/-- Hölder's inequality for two terms and three factors, as an identity: the defect is a sum of
two `normN` (AM–GM) terms. -/
theorem holder_identity (α β x1 x2 x3 y1 y2 y3 : ℚ) :
    (α * x1 ^ 3 + β * y1 ^ 3) * (α * x2 ^ 3 + β * y2 ^ 3) * (α * x3 ^ 3 + β * y3 ^ 3) -
        (α * (x1 * x2 * x3) + β * (y1 * y2 * y3)) ^ 3 =
      α ^ 2 * β * normN (x2 * x3 * y1) (x1 * x3 * y2) (x1 * x2 * y3) +
        α * β ^ 2 * normN (x1 * y2 * y3) (x2 * y1 * y3) (x3 * y1 * y2) := by
  simp only [normN]
  ring

lemma normN_nonneg {a b c : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ normN a b c := by
  rw [normN_eq]
  positivity

lemma eq_of_normN_eq_zero {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : normN a b c = 0) :
    a = b := by
  rw [normN_eq] at h
  have hs : 0 < a + b + c := by linarith
  have hq : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 0 := by
    have h2 : (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact h3
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- **Chord sign obstruction.**  On `αX³ + βY³ = γZ³` with `α, β > 0` (any `γ`), let `P, Q` be points
whose first two coordinates are positive and `T = d₂P − d₁Q` their chord third point.  If the first
two coordinates of `T` are also positive, then `P` and `Q` have the same ratio `X : Y` (so they are
the same projective point).
The fixed-ratio cubic `K_r` has this shape after permuting coordinates and possibly negating the
equation, because its coefficients `D₂ − D₁, −D₂, D₁` sum to zero; so for two distinct positive
columns the chord third point is never a positive column. -/
theorem chord_not_pos {α β γ p0 p1 p2 q0 q1 q2 : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (hp0 : 0 < p0) (hp1 : 0 < p1) (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hP : α * p0 ^ 3 + β * p1 ^ 3 = γ * p2 ^ 3) (hQ : α * q0 ^ 3 + β * q1 ^ 3 = γ * q2 ^ 3)
    (ht0 : 0 < (α * q0 ^ 2 * p0 + β * q1 ^ 2 * p1 - γ * q2 ^ 2 * p2) * p0 -
      (α * p0 ^ 2 * q0 + β * p1 ^ 2 * q1 - γ * p2 ^ 2 * q2) * q0)
    (ht1 : 0 < (α * q0 ^ 2 * p0 + β * q1 ^ 2 * p1 - γ * q2 ^ 2 * p2) * p1 -
      (α * p0 ^ 2 * q0 + β * p1 ^ 2 * q1 - γ * p2 ^ 2 * q2) * q1) :
    p0 * q1 = q0 * p1 := by
  set d1 := α * p0 ^ 2 * q0 + β * p1 ^ 2 * q1 - γ * p2 ^ 2 * q2
  set d2 := α * q0 ^ 2 * p0 + β * q1 ^ 2 * p1 - γ * q2 ^ 2 * p2
  set t0 := d2 * p0 - d1 * q0
  set t1 := d2 * p1 - d1 * q1
  set t2 := d2 * p2 - d1 * q2
  -- `T` lies on the curve and the three points satisfy the product relation
  have hT : α * t0 ^ 3 + β * t1 ^ 3 = γ * t2 ^ 3 := by
    simp only [t0, t1, t2, d1, d2]
    linear_combination (α * q0 ^ 2 * p0 + β * q1 ^ 2 * p1 - γ * q2 ^ 2 * p2) ^ 3 * hP -
      (α * p0 ^ 2 * q0 + β * p1 ^ 2 * q1 - γ * p2 ^ 2 * q2) ^ 3 * hQ
  have hprod : α * (p0 * q0 * t0) + β * (p1 * q1 * t1) = γ * (p2 * q2 * t2) := by
    simp only [t0, t1, t2, d1, d2]
    ring
  -- Hölder with equality
  have hH := holder_identity α β p0 q0 t0 p1 q1 t1
  have hlhs : (α * p0 ^ 3 + β * p1 ^ 3) * (α * q0 ^ 3 + β * q1 ^ 3) * (α * t0 ^ 3 + β * t1 ^ 3) -
      (α * (p0 * q0 * t0) + β * (p1 * q1 * t1)) ^ 3 = 0 := by
    rw [hP, hQ, hT, hprod]
    ring
  rw [hlhs] at hH
  have hN1 := normN_nonneg (by positivity : 0 ≤ q0 * t0 * p1) (by positivity : 0 ≤ p0 * t0 * q1)
    (by positivity : 0 ≤ p0 * q0 * t1)
  have hN2 := normN_nonneg (by positivity : 0 ≤ p0 * q1 * t1) (by positivity : 0 ≤ q0 * p1 * t1)
    (by positivity : 0 ≤ t0 * p1 * q1)
  have hz : normN (q0 * t0 * p1) (p0 * t0 * q1) (p0 * q0 * t1) = 0 := by
    have h1 : 0 ≤ α ^ 2 * β * normN (q0 * t0 * p1) (p0 * t0 * q1) (p0 * q0 * t1) := by positivity
    have h2 : 0 ≤ α * β ^ 2 * normN (p0 * q1 * t1) (q0 * p1 * t1) (t0 * p1 * q1) := by positivity
    have h3 : α ^ 2 * β * normN (q0 * t0 * p1) (p0 * t0 * q1) (p0 * q0 * t1) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exfalso; have : 0 < α ^ 2 * β := by positivity
      linarith
    · exact h4
  have he := eq_of_normN_eq_zero (by positivity) (by positivity) (by positivity) hz
  -- `q0 t0 p1 = p0 t0 q1` and `t0 > 0`
  have : t0 * (q0 * p1 - p0 * q1) = 0 := by linear_combination he
  rcases mul_eq_zero.mp this with h5 | h5
  · exact absurd h5 (ne_of_gt ht0)
  · linarith

end OMA.WitnessFixedRatio

#print axioms OMA.WitnessFixedRatio.normN_eq
#print axioms OMA.WitnessFixedRatio.partner_gaps
#print axioms OMA.WitnessFixedRatio.partner_grid
#print axioms OMA.WitnessFixedRatio.shift_ratio
#print axioms OMA.WitnessFixedRatio.shift_eq_partner
#print axioms OMA.WitnessFixedRatio.partner_not_pos
#print axioms OMA.WitnessFixedRatio.span_identity
#print axioms OMA.WitnessFixedRatio.span_third
#print axioms OMA.WitnessFixedRatio.diag_tangent
#print axioms OMA.WitnessFixedRatio.diag_chord
#print axioms OMA.WitnessFixedRatio.gap_point_not_pos
#print axioms OMA.WitnessFixedRatio.tangential_not_pos
#print axioms OMA.WitnessFixedRatio.holder_identity
#print axioms OMA.WitnessFixedRatio.chord_not_pos
