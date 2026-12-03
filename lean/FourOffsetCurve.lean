import ShapeTranslate

/-!
# Four offsets: the shape curve, its smoothness, and the remaining inputs

Four offsets `d₀, …, d₃` are realized when `yᵢ³ = b + L dᵢ` for positive `yᵢ`, `b`, `L`.
Signed solutions with one shared base `b` and one shared scale `L` (any signs, `L = 0`
allowed) form the *shape curve* `X_d ⊂ ℙ³`, cut out by two diagonal cubics.

Kernel-checked here:

* `onCurve_iff`: `X_d` is the common zero set of the cubics `F2 d`, `F3 d`.
* `jacobian_rank_two`: over any field with `3 ≠ 0` and distinct offsets, the Jacobian of
  `(F2 d, F3 d)` (formal partial derivatives) has a non-zero `2 × 2` minor at every non-zero
  common zero.  So `X_d` is a smooth complete intersection of two cubics in `ℙ³`.
* `shapes_finite`: if `X_d(ℚ) ⊂ ℙ³(ℚ)` is finite, there are finitely many shapes `b/L` of
  realizations, for the four offsets and for every offset set containing them
  (`shapesOf_subset`).
* `pair_quotient`, `not_realizable_of_pair_curve`: a realization gives a point with `t > 0`
  on the genus-two curve `s² = (d₃-d₄)² t⁶ + B t³ + (d₁-d₂)²` with `t = y₁y₂/(y₃y₄)`.  The four
  offsets are excluded once that curve has no such point with `t ≠ 1` and one cube test fails.
* `second_target`, `first_target`, `control_target`, `control_target_small`: explicit
  four-subsets excluded once one explicit genus-two curve has no rational point with `t > 0`,
  `t ≠ 1`.
* `first_special`, `second_special`, `control_special`: complete enumeration of the
  progression-free, non-rectangle four-subsets whose paired gaps have a cube ratio (the only
  ones whose genus-two quotients have the extra involution `t ↦ m²/t`).

Not proved here (external, see `four_offset_curve.md`): that a smooth complete intersection of
two cubics in `ℙ³` is a geometrically irreducible curve of genus `10` (adjunction,
connectedness), and Faltings' theorem.  Together they give `FaltingsShapeInput`, which is
only ever a hypothesis here.
-/

namespace OMA.SemiMagicCubes.FourOffsetCurve

open MvPolynomial ShapeTranslate
open scoped LinearAlgebra.Projectivization

section Curve

variable {K : Type*} [Field K]

/-- Signed points with one shared base and one shared scale. -/
def OnCurve (d y : Fin 4 → K) : Prop := ∃ b L : K, ∀ i, y i ^ 3 = b + L * d i

/-- First defining cubic: the relation of offsets `0, 1, 2`. -/
noncomputable def F2 (d : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  C (d 2 - d 1) * X 0 ^ 3 + C (d 0 - d 2) * X 1 ^ 3 + C (d 1 - d 0) * X 2 ^ 3

/-- Second defining cubic: the relation of offsets `0, 1, 3`. -/
noncomputable def F3 (d : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  C (d 3 - d 1) * X 0 ^ 3 + C (d 0 - d 3) * X 1 ^ 3 + C (d 1 - d 0) * X 3 ^ 3

theorem eval_F2 (d y : Fin 4 → K) :
    eval y (F2 d) = (d 2 - d 1) * y 0 ^ 3 + (d 0 - d 2) * y 1 ^ 3 + (d 1 - d 0) * y 2 ^ 3 := by
  simp [F2]

theorem eval_F3 (d y : Fin 4 → K) :
    eval y (F3 d) = (d 3 - d 1) * y 0 ^ 3 + (d 0 - d 3) * y 1 ^ 3 + (d 1 - d 0) * y 3 ^ 3 := by
  simp [F3]

theorem onCurve_iff {d : Fin 4 → K} (hd : d 0 ≠ d 1) (y : Fin 4 → K) :
    OnCurve d y ↔ eval y (F2 d) = 0 ∧ eval y (F3 d) = 0 := by
  rw [eval_F2, eval_F3]
  constructor
  · rintro ⟨b, L, h⟩
    rw [h 0, h 1, h 2, h 3]
    constructor <;> ring
  · rintro ⟨h2, h3⟩
    have hd' : d 1 - d 0 ≠ 0 := sub_ne_zero.mpr hd.symm
    set L := (y 1 ^ 3 - y 0 ^ 3) / (d 1 - d 0)
    have hL : L * (d 1 - d 0) = y 1 ^ 3 - y 0 ^ 3 := div_mul_cancel₀ _ hd'
    refine ⟨y 0 ^ 3 - L * d 0, L, fun i => ?_⟩
    fin_cases i
    · show y 0 ^ 3 = y 0 ^ 3 - L * d 0 + L * d 0
      ring
    · show y 1 ^ 3 = y 0 ^ 3 - L * d 0 + L * d 1
      linear_combination -hL
    · show y 2 ^ 3 = y 0 ^ 3 - L * d 0 + L * d 2
      apply mul_left_cancel₀ hd'
      linear_combination h2 - (d 2 - d 0) * hL
    · show y 3 ^ 3 = y 0 ^ 3 - L * d 0 + L * d 3
      apply mul_left_cancel₀ hd'
      linear_combination h3 - (d 3 - d 0) * hL

/-- Coefficients of `F2`. -/
def c2 (d : Fin 4 → K) : Fin 4 → K := ![d 2 - d 1, d 0 - d 2, d 1 - d 0, 0]

/-- Coefficients of `F3`. -/
def c3 (d : Fin 4 → K) : Fin 4 → K := ![d 3 - d 1, d 0 - d 3, 0, d 1 - d 0]

theorem eval_pderiv_F2 (d y : Fin 4 → K) (i : Fin 4) :
    eval y (pderiv i (F2 d)) = 3 * c2 d i * y i ^ 2 := by
  fin_cases i <;> simp [F2, c2, pderiv_X] <;> ring

theorem eval_pderiv_F3 (d y : Fin 4 → K) (i : Fin 4) :
    eval y (pderiv i (F3 d)) = 3 * c3 d i * y i ^ 2 := by
  fin_cases i <;> simp [F3, c3, pderiv_X] <;> ring

/-- One vanishing minor forces a vanishing coordinate. -/
theorem minor_zero {K : Type*} [Field K] {u v m : K} (h9 : (9 : K) ≠ 0) (hm : m ≠ 0)
    (h : 9 * (u * v) ^ 2 * m = 0) : u = 0 ∨ v = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h h9
    · exact mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  · exact absurd h hm

/-- **Jacobian criterion.** With `3 ≠ 0` and distinct offsets, the Jacobian matrix of
`(F2 d, F3 d)` has rank two at every non-zero common zero. -/
theorem jacobian_rank_two {d : Fin 4 → K} (hd : Function.Injective d) (h3 : (3 : K) ≠ 0)
    {y : Fin 4 → K} (hy : y ≠ 0) (hF2 : eval y (F2 d) = 0) (hF3 : eval y (F3 d) = 0) :
    ∃ i j, eval y (pderiv i (F2 d)) * eval y (pderiv j (F3 d)) -
      eval y (pderiv j (F2 d)) * eval y (pderiv i (F3 d)) ≠ 0 := by
  by_contra hall
  push Not at hall
  simp only [eval_pderiv_F2, eval_pderiv_F3] at hall
  rw [eval_F2] at hF2
  rw [eval_F3] at hF3
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have ne : ∀ i j : Fin 4, i ≠ j → d i - d j ≠ 0 := fun i j h => sub_ne_zero.mpr (hd.ne h)
  have z01 : y 0 = 0 ∨ y 1 = 0 := by
    have h : 3 * (d 2 - d 1) * y 0 ^ 2 * (3 * (d 0 - d 3) * y 1 ^ 2) - 3 * (d 0 - d 2) * y 1 ^ 2 * (3 * (d 3 - d 1) * y 0 ^ 2) = 0 := hall 0 1
    exact minor_zero h9 (mul_ne_zero (ne 0 1 (by decide)) (ne 2 3 (by decide)))
      (by linear_combination h)
  have z02 : y 0 = 0 ∨ y 2 = 0 := by
    have h : 3 * (d 2 - d 1) * y 0 ^ 2 * (3 * 0 * y 2 ^ 2) - 3 * (d 1 - d 0) * y 2 ^ 2 * (3 * (d 3 - d 1) * y 0 ^ 2) = 0 := hall 0 2
    exact minor_zero h9 (mul_ne_zero (ne 0 1 (by decide)) (ne 3 1 (by decide)))
      (by linear_combination h)
  have z03 : y 0 = 0 ∨ y 3 = 0 := by
    have h : 3 * (d 2 - d 1) * y 0 ^ 2 * (3 * (d 1 - d 0) * y 3 ^ 2) - 3 * 0 * y 3 ^ 2 * (3 * (d 3 - d 1) * y 0 ^ 2) = 0 := hall 0 3
    exact minor_zero h9 (mul_ne_zero (ne 2 1 (by decide)) (ne 1 0 (by decide)))
      (by linear_combination h)
  have z12 : y 1 = 0 ∨ y 2 = 0 := by
    have h : 3 * (d 0 - d 2) * y 1 ^ 2 * (3 * 0 * y 2 ^ 2) - 3 * (d 1 - d 0) * y 2 ^ 2 * (3 * (d 0 - d 3) * y 1 ^ 2) = 0 := hall 1 2
    exact minor_zero h9 (mul_ne_zero (ne 1 0 (by decide)) (ne 3 0 (by decide)))
      (by linear_combination h)
  have z13 : y 1 = 0 ∨ y 3 = 0 := by
    have h : 3 * (d 0 - d 2) * y 1 ^ 2 * (3 * (d 1 - d 0) * y 3 ^ 2) - 3 * 0 * y 3 ^ 2 * (3 * (d 0 - d 3) * y 1 ^ 2) = 0 := hall 1 3
    exact minor_zero h9 (mul_ne_zero (ne 0 2 (by decide)) (ne 1 0 (by decide)))
      (by linear_combination h)
  have z23 : y 2 = 0 ∨ y 3 = 0 := by
    have h : 3 * (d 1 - d 0) * y 2 ^ 2 * (3 * (d 1 - d 0) * y 3 ^ 2) - 3 * 0 * y 3 ^ 2 * (3 * 0 * y 2 ^ 2) = 0 := hall 2 3
    exact minor_zero h9 (mul_ne_zero (ne 1 0 (by decide)) (ne 1 0 (by decide)))
      (by linear_combination h)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
  fin_cases k
  · have hk : y 0 ≠ 0 := hk
    have e1 := z01.resolve_left hk
    have e2 := z02.resolve_left hk
    rw [e1, e2] at hF2
    exact (mul_ne_zero (ne 2 1 (by decide)) (pow_ne_zero 3 hk)) (by linear_combination hF2)
  · have hk : y 1 ≠ 0 := hk
    have e0 := z01.resolve_right hk
    have e2 := z12.resolve_left hk
    rw [e0, e2] at hF2
    exact (mul_ne_zero (ne 0 2 (by decide)) (pow_ne_zero 3 hk)) (by linear_combination hF2)
  · have hk : y 2 ≠ 0 := hk
    have e0 := z02.resolve_right hk
    have e1 := z12.resolve_right hk
    rw [e0, e1] at hF2
    exact (mul_ne_zero (ne 1 0 (by decide)) (pow_ne_zero 3 hk)) (by linear_combination hF2)
  · have hk : y 3 ≠ 0 := hk
    have e0 := z03.resolve_right hk
    have e1 := z13.resolve_right hk
    rw [e0, e1] at hF3
    exact (mul_ne_zero (ne 1 0 (by decide)) (pow_ne_zero 3 hk)) (by linear_combination hF3)

end Curve

/-! ### Rational points and shapes -/

/-- Rational points of the shape curve in `ℙ³(ℚ)` (signed, shared base and scale). -/
def curvePoints (d : Fin 4 → ℚ) : Set (ℙ ℚ (Fin 4 → ℚ)) := {p | OnCurve d p.rep}

theorem onCurve_smul {d y : Fin 4 → ℚ} (a : ℚ) (h : OnCurve d y) : OnCurve d (a • y) := by
  obtain ⟨b, L, h⟩ := h
  refine ⟨a ^ 3 * b, a ^ 3 * L, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_pow, h i]; ring

/-- The shape `base/scale` read off from a point. -/
def shapeOf (d y : Fin 4 → ℚ) : ℚ := y 0 ^ 3 * (d 1 - d 0) / (y 1 ^ 3 - y 0 ^ 3) - d 0

theorem shapeOf_smul (d y : Fin 4 → ℚ) {a : ℚ} (ha : a ≠ 0) :
    shapeOf d (a • y) = shapeOf d y := by
  unfold shapeOf
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [show a ^ 3 * y 0 ^ 3 * (d 1 - d 0) = a ^ 3 * (y 0 ^ 3 * (d 1 - d 0)) by ring,
    show a ^ 3 * y 1 ^ 3 - a ^ 3 * y 0 ^ 3 = a ^ 3 * (y 1 ^ 3 - y 0 ^ 3) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 3 ha)]

/-- Shapes `b/L` of realizations (positive base, scale and roots) of an offset set. -/
def shapesOf (D : Set ℚ) : Set ℚ :=
  {x | ∃ b L : ℚ, 0 < b ∧ 0 < L ∧ x = b / L ∧ ∀ e ∈ D, ∃ y : ℚ, 0 < y ∧ y ^ 3 = b + L * e}

theorem realizable_iff_shapes (D : Set ℚ) : Realizable D ↔ (shapesOf D).Nonempty := by
  constructor
  · rintro ⟨b, L, hb, hL, h⟩
    exact ⟨b / L, b, L, hb, hL, rfl, h⟩
  · rintro ⟨x, b, L, hb, hL, -, h⟩
    exact ⟨b, L, hb, hL, h⟩

/-- More offsets, fewer shapes. -/
theorem shapesOf_subset {D E : Set ℚ} (h : E ⊆ D) : shapesOf D ⊆ shapesOf E := by
  rintro x ⟨b, L, hb, hL, hx, hy⟩
  exact ⟨b, L, hb, hL, hx, fun e he => hy e (h he)⟩

/-- Every shape of the four offsets is read off from a rational point of the shape curve. -/
theorem shapes_subset {d : Fin 4 → ℚ} (hd : d 0 ≠ d 1) :
    shapesOf (Set.range d) ⊆ (fun p => shapeOf d p.rep) '' curvePoints d := by
  rintro x ⟨b, L, hb, hL, rfl, hy⟩
  choose y hy0 hy using fun i => hy (d i) ⟨i, rfl⟩
  have hne : y ≠ 0 := fun h => (hy0 0).ne' (by rw [h]; rfl)
  set p := Projectivization.mk ℚ y hne with hp
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' ℚ p.rep y p.rep_nonzero hne).mp (Projectivization.mk_rep p)
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply p.rep_nonzero
    rw [← ha, zero_smul]
  refine ⟨p, ?_, ?_⟩
  · show OnCurve d p.rep
    rw [← ha]
    exact onCurve_smul a ⟨b, L, hy⟩
  · show shapeOf d p.rep = b / L
    rw [← ha, shapeOf_smul d y ha0]
    unfold shapeOf
    rw [hy 0, hy 1, show b + L * d 1 - (b + L * d 0) = L * (d 1 - d 0) by ring]
    have hd' : d 1 - d 0 ≠ 0 := sub_ne_zero.mpr hd.symm
    field_simp
    ring

/-- Finitely many rational points on the shape curve give finitely many shapes. -/
theorem shapes_finite {d : Fin 4 → ℚ} (hd : d 0 ≠ d 1) (h : (curvePoints d).Finite) :
    (shapesOf (Set.range d)).Finite :=
  (h.image _).subset (shapes_subset hd)

/-- The external input: finiteness of `X_d(ℚ)` for distinct offsets.  It follows from
`jacobian_rank_two` together with adjunction (genus `10`), connectedness of complete
intersections, and Faltings' theorem; none of these is formalized, so this is only ever
used as a hypothesis. -/
def FaltingsShapeInput : Prop :=
  ∀ d : Fin 4 → ℚ, Function.Injective d → (curvePoints d).Finite

/-- Under the external input, any offset set with four distinct offsets has finitely many
shapes. -/
theorem shapesOf_finite (H : FaltingsShapeInput) {D : Set ℚ} {d : Fin 4 → ℚ}
    (hd : Function.Injective d) (hD : ∀ i, d i ∈ D) : (shapesOf D).Finite :=
  (shapes_finite (hd.ne (by decide)) (H d hd)).subset
    (shapesOf_subset (by rintro _ ⟨i, rfl⟩; exact hD i))

/-! ### Genus-two quotients -/

/-- A realization gives a point with `t > 0` on the genus-two quotient
`s² = (d₃-d₄)² t⁶ + B t³ + (d₁-d₂)²`, where `t = y₁y₂/(y₃y₄)` and `x = b/L`. -/
theorem pair_quotient {d1 d2 d3 d4 b L y1 y2 y3 y4 : ℚ} (hL : 0 < L) (h1 : 0 < y1)
    (h2 : 0 < y2) (h3 : 0 < y3) (h4 : 0 < y4) (e1 : y1 ^ 3 = b + L * d1)
    (e2 : y2 ^ 3 = b + L * d2) (e3 : y3 ^ 3 = b + L * d3) (e4 : y4 ^ 3 = b + L * d4) :
    0 < y1 * y2 / (y3 * y4) ∧
    (b / L + d1) * (b / L + d2) = (y1 * y2 / (y3 * y4)) ^ 3 * ((b / L + d3) * (b / L + d4)) ∧
    (2 * (1 - (y1 * y2 / (y3 * y4)) ^ 3) * (b / L) + (d1 + d2) -
        (y1 * y2 / (y3 * y4)) ^ 3 * (d3 + d4)) ^ 2 =
      (d3 - d4) ^ 2 * (y1 * y2 / (y3 * y4)) ^ 6 +
        (4 * d1 * d2 + 4 * d3 * d4 - 2 * (d1 + d2) * (d3 + d4)) * (y1 * y2 / (y3 * y4)) ^ 3 +
          (d1 - d2) ^ 2 := by
  set t := y1 * y2 / (y3 * y4)
  set x := b / L
  have ht : t * (y3 * y4) = y1 * y2 := div_mul_cancel₀ _ (by positivity)
  have hx : x * L = b := div_mul_cancel₀ _ hL.ne'
  have hQ : (x + d1) * (x + d2) = t ^ 3 * ((x + d3) * (x + d4)) := by
    have hc : t ^ 3 * (y3 ^ 3 * y4 ^ 3) = y1 ^ 3 * y2 ^ 3 := by
      linear_combination (t ^ 2 * (y3 * y4) ^ 2 + t * (y3 * y4) * (y1 * y2) + (y1 * y2) ^ 2) * ht
    rw [e1, e2, e3, e4, ← hx] at hc
    apply mul_left_cancel₀ (pow_ne_zero 2 hL.ne')
    linear_combination -hc
  refine ⟨by positivity, hQ, ?_⟩
  linear_combination 4 * (1 - t ^ 3) * hQ

/-- **Conditional exclusion.** If the genus-two quotient has no rational point with `t > 0`,
`t ≠ 1`, and the `t = 1` shape `x₀` fails one cube test, the four offsets are not realizable. -/
theorem not_realizable_of_pair_curve {d1 d2 d3 d4 : ℚ} (hrect : d1 + d2 ≠ d3 + d4)
    (hC : ∀ t s : ℚ, 0 < t → s ^ 2 = (d3 - d4) ^ 2 * t ^ 6 +
      (4 * d1 * d2 + 4 * d3 * d4 - 2 * (d1 + d2) * (d3 + d4)) * t ^ 3 + (d1 - d2) ^ 2 → t = 1)
    (hx0 : ∀ r : ℚ, r ^ 3 * ((d3 * d4 - d1 * d2) / (d1 + d2 - d3 - d4) + d3) ≠
      (d3 * d4 - d1 * d2) / (d1 + d2 - d3 - d4) + d1) :
    ¬ Realizable {d1, d2, d3, d4} := by
  rintro ⟨b, L, hb, hL, hD⟩
  obtain ⟨y1, h1, e1⟩ := hD d1 (by simp)
  obtain ⟨y2, h2, e2⟩ := hD d2 (by simp)
  obtain ⟨y3, h3, e3⟩ := hD d3 (by simp)
  obtain ⟨y4, h4, e4⟩ := hD d4 (by simp)
  obtain ⟨ht, hQ, hs⟩ := pair_quotient hL h1 h2 h3 h4 e1 e2 e3 e4
  have t1 := hC _ _ ht hs
  rw [t1, one_pow, one_mul] at hQ
  have hden : d1 + d2 - d3 - d4 ≠ 0 := fun h => hrect (by linarith)
  have hx : b / L = (d3 * d4 - d1 * d2) / (d1 + d2 - d3 - d4) := by
    rw [eq_div_iff hden]; linear_combination hQ
  apply hx0 (y1 / y3)
  rw [← hx, div_pow, e1, e3]
  have hL' := hL.ne'
  have h3' : b + L * d3 ≠ 0 := by rw [← e3]; positivity
  field_simp

/-! ### Cube gap ratios in the three tables -/

/-- `n` is a perfect cube (valid for `n < 400³`). -/
def isCube (n : ℕ) : Bool := (List.range 400).any fun k => k ^ 3 == n

/-- A sorted four-subset with no three-term progression, not a rectangle, and with a pairing
whose gap ratio `g/h` is a rational cube (`g h²` a perfect cube). -/
def special : List ℕ → Bool
  | [a, b, c, e] =>
    a + c != 2 * b && a + e != 2 * b && a + e != 2 * c && b + e != 2 * c && a + e != b + c &&
      (isCube ((b - a) * (e - c) ^ 2) || isCube ((c - a) * (e - b) ^ 2) ||
        isCube ((e - a) * (c - b) ^ 2))
  | _ => false

/-- Second table, sorted. -/
def secondCells : List ℕ := [0, 3, 60, 63, 130, 133, 231, 291, 361]
/-- First table, sorted. -/
def firstCells : List ℕ := [0, 1, 14, 45, 46, 59, 105, 106, 119]
/-- The control `84·(1 + {0,25,52} + {0,18,33})`, divided by `84`, sorted. -/
def controlCells : List ℕ := [1, 19, 26, 34, 44, 53, 59, 71, 86]

theorem second_special : ∀ S ∈ secondCells.sublistsLen 4, special S = false := by
  decide +kernel

theorem first_special : ∀ S ∈ firstCells.sublistsLen 4,
    special S = true ↔ S = [1, 46, 59, 105] ∨ S = [1, 105, 106, 119] := by
  decide +kernel

theorem control_special : ∀ S ∈ controlCells.sublistsLen 4,
    special S = true ↔ S = [26, 34, 44, 71] ∨ S = [26, 34, 59, 86] := by
  decide +kernel

/-! ### Explicit genus-two targets

Progression-free, non-rectangle four-subsets: one per supplied table and two in the control.
PARI finds no rational point with `t > 0`, `t ≠ 1` of naive height at most `30000` on these
curves (external search).  The hypotheses `hC` are the exact remaining inputs. -/

theorem not_cube_of_val (p : ℕ) [Fact p.Prime] {q : ℚ} (h : ¬ (3 : ℤ) ∣ padicValRat p q)
    (r : ℚ) : r ^ 3 ≠ q := by
  intro e
  apply h
  rw [← e, padicValRat.pow]
  exact ⟨padicValRat p r, by push_cast; ring⟩

theorem val_nat_zero (p : ℕ) [Fact p.Prime] {n : ℕ} (h : ¬ p ∣ n) :
    padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h]; rfl

theorem val_self (p : ℕ) [hp : Fact p.Prime] : padicValRat p (p : ℚ) = 1 :=
  padicValRat.self hp.out.one_lt

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Second table, offsets `0, 63, 133, 231`, pairing `{0, 133 | 63, 231}`. -/
theorem second_target
    (hC : ∀ t s : ℚ, 0 < t → s ^ 2 = 576 * t ^ 6 - 408 * t ^ 3 + 361 → t = 1) :
    ¬ Realizable {0, 133, 63, 231} := by
  refine not_realizable_of_pair_curve (by norm_num)
    (fun t s ht hs => hC t (s / 7) ht (by rw [div_pow]; linear_combination hs / 49)) ?_
  intro r h
  have e := eq_div_of_mul_eq (by norm_num) h
  norm_num at e
  refine not_cube_of_val 11 ?_ r e
  rw [show (33 / 10 : ℚ) = ((11 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) / ((10 : ℕ) : ℚ) by norm_num,
    padicValRat.div (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num),
    val_self, val_nat_zero 11 (by norm_num), val_nat_zero 11 (by norm_num)]
  decide

/-- First table, offsets `14, 45, 46, 59`, pairing `{14, 46 | 45, 59}`. -/
theorem first_target
    (hC : ∀ t s : ℚ, 0 < t → s ^ 2 = 49 * t ^ 6 + 179 * t ^ 3 + 256 → t = 1) :
    ¬ Realizable {14, 46, 45, 59} := by
  refine not_realizable_of_pair_curve (by norm_num)
    (fun t s ht hs => hC t (s / 2) ht (by rw [div_pow]; linear_combination hs / 4)) ?_
  intro r h
  have e := eq_div_of_mul_eq (by norm_num) h
  norm_num at e
  refine not_cube_of_val 5 ?_ r e
  rw [show (45 : ℚ) = ((5 : ℕ) : ℚ) * ((9 : ℕ) : ℚ) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), val_self, val_nat_zero 5 (by norm_num)]
  decide

/-- Control, offsets `84 · (26, 44, 53, 59)`, pairing `{26, 44 | 53, 59}`. -/
theorem control_target
    (hC : ∀ t s : ℚ, 0 < t → s ^ 2 = t ^ 6 + 39 * t ^ 3 + 9 → t = 1) :
    ¬ Realizable {2184, 3696, 4452, 4956} := by
  refine not_realizable_of_pair_curve (by norm_num)
    (fun t s ht hs => hC t (s / 504) ht (by rw [div_pow]; linear_combination hs / 254016)) ?_
  intro r h
  have e := eq_div_of_mul_eq (by norm_num) h
  norm_num at e
  refine not_cube_of_val 3 ?_ r e
  rw [show (-(11 / 3) : ℚ) = -(((11 : ℕ) : ℚ) / ((3 : ℕ) : ℚ)) by norm_num, padicValRat.neg,
    padicValRat.div (by norm_num) (by norm_num), val_self, val_nat_zero 3 (by norm_num)]
  decide

/-- Control, offsets `84 · (44, 53, 59, 71)`, pairing `{44, 53 | 59, 71}`; the genus-two curve
of smallest conductor (`1476225`) among the control targets. -/
theorem control_target_small
    (hC : ∀ t s : ℚ, 0 < t → s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9 → t = 1) :
    ¬ Realizable {3696, 4452, 4956, 5964} := by
  refine not_realizable_of_pair_curve (by norm_num)
    (fun t s ht hs => hC t (s / 252) ht (by rw [div_pow]; linear_combination hs / 63504)) ?_
  intro r h
  have e := eq_div_of_mul_eq (by norm_num) h
  norm_num at e
  refine not_cube_of_val 2 ?_ r e
  rw [show (-(9 / 2) : ℚ) = -(((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) by norm_num, padicValRat.neg,
    padicValRat.div (by norm_num) (by norm_num), val_self, val_nat_zero 2 (by norm_num)]
  decide

/-! ### `control_target_small`: exact coverings of `s² = 16t⁶ + 96t³ + 9`

* `kummer_cover`: with `u = s + 4t³ + 3`, `(2t)³ (u + 9) = u (u - 6)`.  The second factorization
  uses `u - 6 = s + 4t³ - 3` and gives the same four linear forms `a, a - 6b, b, a + 9b`.  Their
  cube-twist descent is the cover `X → C` of `pair_quotient`, so it cannot by itself separate
  realizations from the trivial point (see `four_offset_curve.md`).
* `phi1_on`, `phi2_on`: over any field of characteristic zero with `m³ = 3/4` and `α² = 3m` (for example
  `ℚ(∛6)`, `m = ∛6/2`, `α = ∛36/2`) the maps
  `(t, s) ↦ (6mt/(t+m)², 3m²s/(α(t+m)³))` and `(t, s) ↦ (10mt/(t-m)², 5m²s/(α(t-m)³))`
  send the curve to `Y² = X³ + 9X² - 36X + 36` and `Y² = X³ + 9X² + 60X + 100`.  These are the
  elliptic factors used for the external 2-descent and Chabauty computations. -/

theorem kummer_cover {K : Type*} [Field K] {t s : K} (h : s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9) :
    (2 * t) ^ 3 * ((s + 4 * t ^ 3 + 3) + 9) = (s + 4 * t ^ 3 + 3) * ((s + 4 * t ^ 3 + 3) - 6) := by
  linear_combination -h

theorem phi1_on {K : Type*} [Field K] [CharZero K] {m α t s : K} (hm : m ^ 3 = 3 / 4) (ha : α ^ 2 = 3 * m)
    (h : s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9) (ht : t + m ≠ 0) (hα : α ≠ 0) :
    (3 * m ^ 2 * s / (α * (t + m) ^ 3)) ^ 2 = (6 * m * t / (t + m) ^ 2) ^ 3 +
      9 * (6 * m * t / (t + m) ^ 2) ^ 2 - 36 * (6 * m * t / (t + m) ^ 2) + 36 := by
  have key : (3 * m ^ 2 * s) ^ 2 = α ^ 2 * ((6 * m * t) ^ 3 + 9 * (6 * m * t) ^ 2 * (t + m) ^ 2 -
      36 * (6 * m * t) * (t + m) ^ 4 + 36 * (t + m) ^ 6) := by
    linear_combination 9 * m ^ 4 * h - (36 * m ^ 6 + 288 * t ^ 3 * m ^ 3 + 36 * t ^ 6) * ha +
      (-108 * m ^ 4 + 144 * t ^ 6 * m) * hm
  have e : (3 * m ^ 2 * s / (α * (t + m) ^ 3)) ^ 2 - ((6 * m * t / (t + m) ^ 2) ^ 3 +
      9 * (6 * m * t / (t + m) ^ 2) ^ 2 - 36 * (6 * m * t / (t + m) ^ 2) + 36) =
      ((3 * m ^ 2 * s) ^ 2 - α ^ 2 * ((6 * m * t) ^ 3 + 9 * (6 * m * t) ^ 2 * (t + m) ^ 2 -
        36 * (6 * m * t) * (t + m) ^ 4 + 36 * (t + m) ^ 6)) / (α ^ 2 * (t + m) ^ 6) := by
    field_simp
  rw [key, sub_self, zero_div] at e
  exact sub_eq_zero.mp e

theorem phi2_on {K : Type*} [Field K] [CharZero K] {m α t s : K} (hm : m ^ 3 = 3 / 4) (ha : α ^ 2 = 3 * m)
    (h : s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9) (ht : t - m ≠ 0) (hα : α ≠ 0) :
    (5 * m ^ 2 * s / (α * (t - m) ^ 3)) ^ 2 = (10 * m * t / (t - m) ^ 2) ^ 3 +
      9 * (10 * m * t / (t - m) ^ 2) ^ 2 + 60 * (10 * m * t / (t - m) ^ 2) + 100 := by
  have key : (5 * m ^ 2 * s) ^ 2 = α ^ 2 * ((10 * m * t) ^ 3 + 9 * (10 * m * t) ^ 2 * (t - m) ^ 2 +
      60 * (10 * m * t) * (t - m) ^ 4 + 100 * (t - m) ^ 6) := by
    linear_combination 25 * m ^ 4 * h - (100 * m ^ 6 + 800 * t ^ 3 * m ^ 3 + 100 * t ^ 6) * ha +
      (-300 * m ^ 4 + 400 * t ^ 6 * m) * hm
  have e : (5 * m ^ 2 * s / (α * (t - m) ^ 3)) ^ 2 - ((10 * m * t / (t - m) ^ 2) ^ 3 +
      9 * (10 * m * t / (t - m) ^ 2) ^ 2 + 60 * (10 * m * t / (t - m) ^ 2) + 100) =
      ((5 * m ^ 2 * s) ^ 2 - α ^ 2 * ((10 * m * t) ^ 3 + 9 * (10 * m * t) ^ 2 * (t - m) ^ 2 +
        60 * (10 * m * t) * (t - m) ^ 4 + 100 * (t - m) ^ 6)) / (α ^ 2 * (t - m) ^ 6) := by
    field_simp
  rw [key, sub_self, zero_div] at e
  exact sub_eq_zero.mp e

/-! ### `control_target_small`: algebraic inputs of the rank and sieve arguments

* `phi1_pullback`: `dX/(2Y)` pulls back under `phi1` to `-2m (t - m) dt/s` (quotient-rule
  derivative of the abscissa `6mt/(t+m)²`, then division by `2Y`).  With `α = 2m²` the ordinate is `3s/(2(t+m)³)`.
* `trace_zero_diff`: for the three roots `mⱼ` of `z³ - c`, the pulled-back differentials
  `-2mⱼ(t - mⱼ) dt/s` sum to zero, so `Σⱼ phi1^{σⱼ} : C → E` is constant and `phi1` maps `C(ℚ)` into
  the trace-zero subgroup of `E(ℚ(∛6))`.
* `diff_independent`: two of them are linearly independent, so `J(C) → Res E` has finite
  kernel.
* `exponent_three_span`: in a group of exponent `3`, `n • g = r` with `3 ∤ n` puts `g` in `ℤ r`
  (the reduction step of the sieve at `7`, where `E(F₇) ≅ (ℤ/3)²`).
* `extra_disk_images`: at the prime of `ℚ(∛6)` above `7` with `m ≡ 6`, every point of the four
  extra disks `t ≡ 2, 4` maps to an affine point with `X = 36t/(t+6)² = 2 ≠ 0`, hence outside
  `{O, ±T₃} = {O} ∪ {X = 0}`. -/

theorem phi1_pullback {K : Type*} [Field K] [CharZero K] {m t s : K} (ht : t + m ≠ 0)
    (hs : s ≠ 0) :
    (6 * m * (t + m) ^ 2 - 6 * m * t * (2 * (t + m))) / ((t + m) ^ 2) ^ 2 =
        6 * m * (m - t) / (t + m) ^ 3 ∧
      6 * m * (m - t) / (t + m) ^ 3 / (2 * (3 * s / (2 * (t + m) ^ 3))) = -2 * m * (t - m) / s := by
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem trace_zero_diff {K : Type*} [Field K] [CharZero K] {m1 m2 m3 c : K}
    (hz : ∀ z : K, (z - m1) * (z - m2) * (z - m3) = z ^ 3 - c) (t : K) :
    m1 * (t - m1) + m2 * (t - m2) + m3 * (t - m3) = 0 := by
  have h0 := hz 0
  have h1 := hz 1
  have hm1 := hz (-1)
  linear_combination (t - (m1 + m2 + m3)) * h0 - (t - (m1 + m2 + m3)) / 2 * h1 -
    (t - (m1 + m2 + m3)) / 2 * hm1 + h1 - hm1

theorem diff_independent {K : Type*} [Field K] [CharZero K] {m1 m2 : K} (h1 : m1 ≠ 0)
    (h2 : m2 ≠ 0) (h12 : m1 ≠ m2) :
    (2 * m1 ^ 2) * (-2 * m2) - (-2 * m1) * (2 * m2 ^ 2) ≠ 0 := by
  have : (2 * m1 ^ 2) * (-2 * m2) - (-2 * m1) * (2 * m2 ^ 2) = 4 * m1 * m2 * (m2 - m1) := by ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) (sub_ne_zero.mpr h12.symm)

theorem exponent_three_span {G : Type*} [AddCommGroup G] (h3 : ∀ x : G, 3 • x = 0) {n : ℕ}
    (hn : ¬ 3 ∣ n) {g r : G} (h : n • g = r) : g ∈ AddSubgroup.zmultiples r := by
  have hg : n • g = (n % 3) • g := by
    conv_lhs => rw [← Nat.div_add_mod n 3, add_nsmul, mul_nsmul, h3, nsmul_zero, zero_add]
  have hr := hg ▸ h
  have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : n % 3
  · exact absurd (Nat.dvd_of_mod_eq_zero hm) hn
  · exact ⟨1, by simpa using hr.symm⟩
  · refine ⟨-1, ?_⟩
    have : g = -(2 • g) := by
      have := h3 g
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul] at this
      exact eq_neg_of_add_eq_zero_right this
    show (-1 : ℤ) • r = g
    rw [neg_one_zsmul, ← hr]
    exact this.symm

theorem extra_disk_images : ∀ t s : ZMod 7, (t = 2 ∨ t = 4) →
    s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9 →
      t + 6 ≠ 0 ∧ 6 * 6 * t = 2 * (t + 6) ^ 2 := by
  decide

#print axioms onCurve_iff
#print axioms eval_pderiv_F2
#print axioms eval_pderiv_F3
#print axioms jacobian_rank_two
#print axioms realizable_iff_shapes
#print axioms shapesOf_subset
#print axioms shapes_subset
#print axioms shapes_finite
#print axioms shapesOf_finite
#print axioms pair_quotient
#print axioms not_realizable_of_pair_curve
#print axioms second_special
#print axioms first_special
#print axioms control_special
#print axioms second_target
#print axioms first_target
#print axioms control_target
#print axioms control_target_small
#print axioms kummer_cover
#print axioms phi1_on
#print axioms phi2_on
#print axioms phi1_pullback
#print axioms trace_zero_diff
#print axioms diff_independent
#print axioms exponent_three_span
#print axioms extra_disk_images

end OMA.SemiMagicCubes.FourOffsetCurve

/- ## Status (2026-11-30)

Checked with pinned Lean 4.33.1 (formal-conjectures 9097e2f9) in import order
`ResearchClaims RectangleQuotient ShapeTranslate FourOffsetCurve`: exit 0, no warnings; every
axiom report lists only `propext`, `Classical.choice` and `Quot.sound` (`propext` alone for the
enumerations); no `sorry`, `native_decide` or new axioms.  Not proved: genus `10`,
irreducibility, Faltings (`FaltingsShapeInput` is only a hypothesis), and the hypotheses `hC`
of the explicit targets.
-/
