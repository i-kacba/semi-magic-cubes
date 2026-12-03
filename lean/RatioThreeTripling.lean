import RatioThreeExclusion

/-!
# Termination of the 3-descent on `Y² = X³ + (3X + 36)²`

`E = [0, 9, 0, 216, 1296]` is the curve of `RectangleQuotient.PositivePoint 3 1`. Its rational
points carry Mathlib's group law (`WeierstrassCurve.Affine.Point`). Write `‖·‖` for the 3-adic
norm on `ℚ`. Everything below is proved; the only open input is `Weak3`.

* `triple_some`: if `P = (x, y)` with `y ≠ 0` and `ψ₃(x) ≠ 0`, then `3P` is affine with
  abscissa `φ₃(x)/ψ₃(x)²`, where `ψ₃ = 3x(x + 12)(x² + 432)`. This is computed from Mathlib's
  chord-tangent formulas.
* The local analysis covers every 3-adic residue class of `x`:
  * `big_case`: if `‖x‖ ≥ 1`, then `‖φ₃‖ = ‖x‖⁹` and `‖ψ₃‖ = ‖x‖⁴/3`;
  * `no_valuation_one`: `v₃(x) = 1` is impossible on `E`;
  * `small_case`: if `v₃(x) ≥ 2`, then `‖φ₃‖ = 3⁻¹²` and `‖ψ₃‖ = ‖x‖/243`.
* `affine_triple`: tripling is bounded, with `M = 3`. For every affine `P ≠ (0, ±36)`, the point
  `3P` lies in the formal group with `‖x(3P)‖ ≥ 9·max(1, ‖x(P)‖)`. On formal points
  (`‖x‖ ≥ 1`) the gain is exact, `‖x(3P)‖ = 9‖x(P)‖` (`formal_gain`): the parameter valuation
  rises by exactly one.
* `triple_zero_abscissa`: the points `(0, ±36)` are 3-torsion, and `three_torsion_iff` says they
  are all of it.
* `deep_pow` and `den_of_three_pow`: if `R = 3ⁿ⁺¹ Q` is affine, then `9ⁿ⁺¹` divides the
  denominator of `x(R)`.
* `divisible_eq_zero`: no nonzero rational point is divisible by every power of 3. This is the
  termination, with no height and no Mordell–Weil input.
* `Weak3` is the 3-divisibility (cover) statement `E(ℚ) = 3E(ℚ) + E(ℚ)[3]`. It gives
  `torsion_of_weak3`, `not_positivePoint`, and the ratio-3 grid exclusion
  `grid_ratio_three_of_weak3`. Given termination, `weak3_iff` shows it is equivalent to
  `E(ℚ) = E(ℚ)[3]`: a descent only has to put every point in `3E(ℚ) + E(ℚ)[3]`, with no
  height decrease. `Weak3` is proved in `RatioThreeDescent` (`RatioThreeDescent.weak3`).
-/

namespace OMA.SemiMagicCubes.RatioThreeTripling

open WeierstrassCurve WeierstrassCurve.Affine

/-- The quotient curve `Y² = X³ + (3X + 36)² = X³ + 9X² + 216X + 1296`. -/
abbrev E : WeierstrassCurve ℚ := ⟨0, 9, 0, 216, 1296⟩

/-- Rational points of `E` with Mathlib's group law. -/
abbrev Pt : Type := E.toAffine.Point

def f (x : ℚ) : ℚ := x ^ 3 + 9 * x ^ 2 + 216 * x + 1296

/-- The 3-division polynomial of `E` (here `b₈ = 0`). -/
def psi3 (x : ℚ) : ℚ := 3 * x * (x + 12) * (x ^ 2 + 432)

/-- The numerator of the abscissa of `3P`: `φ₃ = xψ₃² − ψ₂ψ₄`. -/
def phi3 (x : ℚ) : ℚ :=
  x ^ 9 - 2592 * x ^ 7 - 139968 * x ^ 6 - 1119744 * x ^ 5 - 6718464 * x ^ 4 +
    161243136 * x ^ 3 + 2902376448 * x ^ 2 + 34828517376 * x + 139314069504

local notation "N" => padicNorm 3

/-! ## The curve and the tripling formula -/

theorem a₁_eq : E.toAffine.a₁ = 0 := rfl
theorem a₂_eq : E.toAffine.a₂ = 9 := rfl
theorem a₃_eq : E.toAffine.a₃ = 0 := rfl
theorem a₄_eq : E.toAffine.a₄ = 216 := rfl

theorem equation_iff (x y : ℚ) : E.toAffine.Equation x y ↔ y ^ 2 = f x := by
  rw [Affine.equation_iff, a₁_eq, a₃_eq, a₂_eq, a₄_eq, f]
  change _ = _ + _ + _ + 1296 ↔ _
  constructor <;> intro h <;> linear_combination h

theorem disc_ne_zero : E.toAffine.Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem nonsingular_of {x y : ℚ} (h : y ^ 2 = f x) : E.toAffine.Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero disc_ne_zero).mp ((equation_iff x y).mpr h)

theorem negY_eq (x y : ℚ) : E.toAffine.negY x y = -y := by
  simp only [Affine.negY]; ring

theorem three_nsmul (P : Pt) : (3 : ℕ) • P = P + P + P := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]

/-- Tripling in coordinates, from Mathlib's chord-tangent formulas: `x(3P) ψ₃(x)² = φ₃(x)`. -/
theorem triple_some {x y : ℚ} (h : E.toAffine.Nonsingular x y) (hy : y ≠ 0) (hψ : psi3 x ≠ 0) :
    ∃ (x' y' : ℚ) (h' : E.toAffine.Nonsingular x' y'),
      (3 : ℕ) • Point.some x y h = Point.some x' y' h' ∧ x' * psi3 x ^ 2 = phi3 x := by
  have heq : y ^ 2 = f x := (equation_iff x y).mp h.1
  have hf : f x ≠ 0 := heq ▸ pow_ne_zero 2 hy
  have hneg : y ≠ E.toAffine.negY x y := by
    rw [negY_eq]; intro h'; apply hy; linarith
  have hℓ : E.toAffine.slope x x y y = (3 * x ^ 2 + 18 * x + 216) / (2 * y) := by
    rw [slope_of_Y_ne rfl hneg, negY_eq, a₂_eq, a₄_eq, a₁_eq]
    congr 1 <;> ring
  have hx₂ : E.toAffine.addX x x (E.toAffine.slope x x y y) =
      ((3 * x ^ 2 + 18 * x + 216) / (2 * y)) ^ 2 - 9 - 2 * x := by
    rw [hℓ]; simp only [Affine.addX]; ring
  have hy₂ : E.toAffine.addY x x y (E.toAffine.slope x x y y) =
      -((3 * x ^ 2 + 18 * x + 216) / (2 * y) *
        (E.toAffine.addX x x (E.toAffine.slope x x y y) - x) + y) := by
    rw [Affine.addY, negY_eq, hℓ]; simp only [Affine.negAddY]
  have hd : E.toAffine.addX x x (E.toAffine.slope x x y y) - x = -psi3 x / (4 * f x) := by
    rw [hx₂, div_pow, mul_pow, heq]
    field_simp
    simp only [psi3, f]
    ring
  have hdne : E.toAffine.addX x x (E.toAffine.slope x x y y) ≠ x := by
    intro h'
    have : -psi3 x / (4 * f x) = 0 := by rw [← hd, h', sub_self]
    rcases div_eq_zero_iff.mp this with h0 | h0
    · exact hψ (neg_eq_zero.mp h0)
    · exact hf (by linarith)
  rw [three_nsmul, Point.add_self_of_Y_ne hneg, Point.add_of_X_ne hdne]
  refine ⟨_, _, _, rfl, ?_⟩
  rw [slope_of_X_ne hdne]
  generalize E.toAffine.addY x x y (E.toAffine.slope x x y y) = y₂ at hy₂ ⊢
  generalize E.toAffine.addX x x (E.toAffine.slope x x y y) = x₂ at hd hy₂ ⊢
  simp only [Affine.addX]
  have hℓ' : (y₂ - y) / (x₂ - x) =
      -((3 * x ^ 2 + 18 * x + 216) / (2 * y)) + 8 * y * f x / psi3 x := by
    rw [hy₂, hd]
    field_simp
    ring
  have hx₂' : x₂ = x - psi3 x / (4 * f x) := by linear_combination hd
  have hsq : (-((3 * x ^ 2 + 18 * x + 216) / (2 * y)) + 8 * y * f x / psi3 x) ^ 2 =
      (3 * x ^ 2 + 18 * x + 216) ^ 2 / (4 * f x) -
        8 * (3 * x ^ 2 + 18 * x + 216) * f x / psi3 x + 64 * f x ^ 3 / psi3 x ^ 2 := by
    have e : (-((3 * x ^ 2 + 18 * x + 216) / (2 * y)) + 8 * y * f x / psi3 x) ^ 2 =
        (3 * x ^ 2 + 18 * x + 216) ^ 2 / (4 * y ^ 2) -
          8 * (3 * x ^ 2 + 18 * x + 216) * f x / psi3 x +
            64 * y ^ 2 * f x ^ 2 / psi3 x ^ 2 := by
      field_simp
      ring
    rw [e, heq]
    ring
  rw [hℓ', hsq, hx₂']
  field_simp
  simp only [psi3, phi3, f]
  ring

/-- The points `(0, ±36)` are 3-torsion. -/
theorem triple_zero_abscissa {y : ℚ} (h : E.toAffine.Nonsingular 0 y) :
    (3 : ℕ) • Point.some 0 y h = 0 := by
  have heq : y ^ 2 = 1296 := by
    have := (equation_iff 0 y).mp h.1; simp only [f] at this; linarith
  have hy : y ≠ 0 := by rintro rfl; norm_num at heq
  have hneg : y ≠ E.toAffine.negY 0 y := by
    rw [negY_eq]; intro h'; apply hy; linarith
  rw [three_nsmul, Point.add_self_of_Y_ne hneg]
  have hℓ : E.toAffine.slope 0 0 y y = 108 / y := by
    rw [slope_of_Y_ne rfl hneg, negY_eq, a₂_eq, a₄_eq, a₁_eq]
    field_simp
    ring
  have hx : E.toAffine.addX 0 0 (E.toAffine.slope 0 0 y y) = 0 := by
    rw [hℓ]; simp only [Affine.addX]
    field_simp
    linear_combination -9 * heq
  apply Point.add_of_Y_eq hx
  rw [Affine.addY, hx, negY_eq, negY_eq]
  simp only [Affine.negAddY, hx]
  ring

/-! ## 3-adic norms -/

theorem N_three : N 3 = 3⁻¹ := by
  have := padicNorm.padicNorm_p_of_prime (p := 3)
  simpa using this

theorem N_pow (q : ℚ) (n : ℕ) : N (q ^ n) = N q ^ n :=
  IsAbsoluteValue.abv_pow (padicNorm 3) q n

theorem N_lit (k : ℕ) (m : ℤ) {q : ℚ} (hq : q = 3 ^ k * m) : N q ≤ 3⁻¹ ^ k := by
  rw [hq, padicNorm.mul, N_pow, N_three]
  exact mul_le_of_le_one_right (by positivity) (padicNorm.of_int m)

theorem N_unit (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m) {q : ℚ} (hq : q = m) : N q = 1 := by
  rw [hq]; exact (padicNorm.int_eq_one_iff m).mpr hm

/-- The dominant term decides the norm. -/
theorem dom {a b : ℚ} (h : N b < N a) : N (a + b) = N a := by
  rw [padicNorm.add_eq_max_of_ne h.ne']; exact max_eq_left h.le

/-- Horner evaluation of an integer polynomial, constant coefficient first. -/
def horner (s : ℚ) : List ℤ → ℚ
  | [] => 0
  | c :: cs => c + s * horner s cs

theorem horner_le {s : ℚ} (hs : N s ≤ 1) : ∀ l : List ℤ, N (horner s l) ≤ 1
  | [] => by simp [horner]
  | c :: cs => by
    simp only [horner]
    refine padicNorm.nonarchimedean.trans (max_le (padicNorm.of_int c) ?_)
    rw [padicNorm.mul]
    exact mul_le_one₀ hs (padicNorm.nonneg _) (horner_le hs cs)

/-- `1 + 3^k u` with `‖u‖ ≤ 1` and `k ≥ 1` is a 3-adic unit. -/
theorem N_one_add {c u : ℚ} (k : ℕ) (hk : 1 ≤ k) (m : ℤ) (hc : c = 3 ^ k * m) (hu : N u ≤ 1)
    {a : ℚ} (ha : N a = 1) : N (a + c * u) = 1 := by
  rw [dom, ha]
  rw [padicNorm.mul, ha]
  calc N c * N u ≤ 3⁻¹ ^ k * 1 :=
        mul_le_mul (N_lit k m hc) hu (padicNorm.nonneg _) (by positivity)
    _ ≤ 3⁻¹ ^ 1 := by rw [mul_one]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ < 1 := by norm_num

theorem N_pos {q : ℚ} (hq : q ≠ 0) : 0 < N q :=
  lt_of_le_of_ne (padicNorm.nonneg q) (padicNorm.nonzero hq).symm

/-- Formal and unit classes, `‖x‖ ≥ 1`. -/
theorem big_case {x : ℚ} (hx : 1 ≤ N x) :
    N (f x) = N x ^ 3 ∧ N (psi3 x) = N x ^ 4 / 3 ∧ N (phi3 x) = N x ^ 9 := by
  have hx0 : x ≠ 0 := by rintro rfl; rw [padicNorm.zero] at hx; norm_num at hx
  set s := x⁻¹ with hs
  have hNs : N s ≤ 1 := by
    rw [hs, ← one_div, padicNorm.div, padicNorm.one]
    exact div_le_one_of_le₀ hx (padicNorm.nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · have e : f x = x ^ 3 * (1 + 9 * (s * horner s [1, 24, 144])) := by
      simp only [f, horner, hs]; push_cast; field_simp; ring
    rw [e, padicNorm.mul, N_pow, N_one_add 2 (by norm_num) 1 (by norm_num) ?_ padicNorm.one,
      mul_one]
    rw [padicNorm.mul]; exact mul_le_one₀ hNs (padicNorm.nonneg _) (horner_le hNs _)
  · have h12 : N (x + 12) = N x := dom ((N_lit 1 4 (by norm_num)).trans_lt (by
      norm_num; linarith))
    have h432 : N (x ^ 2 + 432) = N x ^ 2 := by
      rw [dom, N_pow]
      rw [N_pow]
      refine (N_lit 3 16 (by norm_num)).trans_lt ?_
      nlinarith
    simp only [psi3]
    rw [padicNorm.mul, padicNorm.mul, padicNorm.mul, N_three, h12, h432]
    ring
  · have e : phi3 x = x ^ 9 * (1 + 81 * (s ^ 2 * horner s
        [-32, -1728, -13824, -82944, 1990656, 35831808, 429981696, 1719926784])) := by
      simp only [phi3, horner, hs]; push_cast; field_simp; ring
    rw [e, padicNorm.mul, N_pow, N_one_add 4 (by norm_num) 1 (by norm_num) ?_ padicNorm.one,
      mul_one]
    rw [padicNorm.mul, N_pow]
    exact mul_le_one₀ (pow_le_one₀ (padicNorm.nonneg _) hNs) (padicNorm.nonneg _)
      (horner_le hNs _)

theorem N_eq_zpow {q : ℚ} (hq : q ≠ 0) : N q = (3 : ℚ) ^ (-padicValRat 3 q) := by
  rw [padicNorm.eq_zpow_of_nonzero hq]; norm_num

/-- `v₃(x) = 1` does not occur on `E`: there `‖y‖² = ‖f(x)‖ = 3⁻³`. -/
theorem no_valuation_one {x y : ℚ} (h : y ^ 2 = f x) : N x ≠ 3⁻¹ := by
  intro hx
  have hx0 : x ≠ 0 := by rintro rfl; rw [padicNorm.zero] at hx; norm_num at hx
  set t := x / 3 with ht
  have hNt : N t = 1 := by rw [ht, padicNorm.div, hx, N_three]; norm_num
  have e : f x = 27 * (t ^ 3 + 3 * horner t [16, 8, 1]) := by
    simp only [f, horner, ht]; push_cast; ring
  have hf : N (f x) = 3⁻¹ ^ 3 := by
    rw [e, padicNorm.mul, N_one_add 1 (le_refl 1) 1 (by norm_num) (horner_le hNt.le _)
      (by rw [N_pow, hNt, one_pow])]
    rw [show (27 : ℚ) = 3 ^ 3 by norm_num, N_pow, N_three, mul_one]
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [← h, zero_pow two_ne_zero, padicNorm.zero] at hf; norm_num at hf
  rw [← h, N_pow, N_eq_zpow hy0, ← zpow_natCast, ← zpow_mul,
    show (3⁻¹ : ℚ) ^ 3 = 3 ^ (-3 : ℤ) by norm_num] at hf
  have := zpow_right_injective₀ (a := (3 : ℚ)) (by norm_num) (by norm_num) hf
  omega

/-- The class reducing to the cusp, `v₃(x) ≥ 2`. -/
theorem small_case {x y : ℚ} (h : y ^ 2 = f x) (hx0 : x ≠ 0) (hx : N x < 1) :
    N x ≤ 9⁻¹ ∧ N (f x) = 3⁻¹ ^ 4 ∧ N (psi3 x) = N x / 243 ∧ N (phi3 x) = 3⁻¹ ^ 12 := by
  have hv : 2 ≤ padicValRat 3 x := by
    have h1 := N_eq_zpow hx0
    have hlt : -padicValRat 3 x < 0 := by
      rw [h1, ← zpow_zero (3 : ℚ)] at hx
      exact (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hx
    have hne : padicValRat 3 x ≠ 1 := by
      intro h1'
      apply no_valuation_one h
      rw [h1, h1']; norm_num
    omega
  have hN : N x ≤ 9⁻¹ := by
    rw [N_eq_zpow hx0, show (9⁻¹ : ℚ) = 3 ^ (-2 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  set t := x / 9 with ht
  have hNt : N t ≤ 1 := by
    rw [ht, padicNorm.div, show (9 : ℚ) = 3 ^ 2 by norm_num, N_pow, N_three]
    rw [div_le_one (by norm_num)]; linarith
  refine ⟨hN, ?_, ?_, ?_⟩
  · have e : f x = 81 * (16 + 3 * horner t [0, 8, 3, 3]) := by
      simp only [f, horner, ht]; push_cast; ring
    rw [e, padicNorm.mul, N_one_add 1 (le_refl 1) 1 (by norm_num) (horner_le hNt _)
      (N_unit 16 (by decide) (by norm_num))]
    rw [show (81 : ℚ) = 3 ^ 4 by norm_num, N_pow, N_three, mul_one]
  · have h12 : x + 12 = 3 * (4 + 3 * t) := by rw [ht]; ring
    have h432 : x ^ 2 + 432 = 27 * (16 + 3 * (t * horner t [0, 1])) := by
      simp only [horner, ht]; push_cast; ring
    have u1 : N (4 + 3 * t) = 1 :=
      N_one_add 1 (le_refl 1) 1 (by norm_num) hNt (N_unit 4 (by decide) (by norm_num))
    have u2 : N (16 + 3 * (t * horner t [0, 1])) = 1 := by
      refine N_one_add 1 (le_refl 1) 1 (by norm_num) ?_ (N_unit 16 (by decide) (by norm_num))
      rw [padicNorm.mul]; exact mul_le_one₀ hNt (padicNorm.nonneg _) (horner_le hNt _)
    simp only [psi3]
    rw [h12, h432, padicNorm.mul, padicNorm.mul, padicNorm.mul, padicNorm.mul, padicNorm.mul,
      u1, u2, N_three, show (27 : ℚ) = 3 ^ 3 by norm_num, N_pow, N_three]
    ring
  · have e : phi3 x = 3 ^ 12 * (2 ^ 18 + 9 * horner t
        [0, 65536, 49152, 24576, -9216, -13824, -15552, -2592, 0, 81]) := by
      simp only [phi3, horner, ht]; push_cast; ring
    rw [e, padicNorm.mul, N_pow, N_three, N_one_add 2 (by norm_num) 1 (by norm_num)
      (horner_le hNt _) (N_unit (2 ^ 18) (by decide) (by norm_num)), mul_one]

/-! ## Bounded tripling into the formal group -/

/-- Every affine point off the 3-torsion triples into the formal group, and
`‖x(3P)‖ ≥ 9·max(1, ‖x(P)‖)`; on formal and unit classes the gain is exactly `9`. -/
theorem affine_triple {x y : ℚ} (h : E.toAffine.Nonsingular x y) (hx0 : x ≠ 0) :
    ∃ (x' y' : ℚ) (h' : E.toAffine.Nonsingular x' y'),
      (3 : ℕ) • Point.some x y h = Point.some x' y' h' ∧ 9 * max 1 (N x) ≤ N x' ∧
        (1 ≤ N x → N x' = 9 * N x) := by
  have heq : y ^ 2 = f x := (equation_iff x y).mp h.1
  have hNx := N_pos hx0
  by_cases hbig : 1 ≤ N x
  · obtain ⟨hf, hψ, hφ⟩ := big_case hbig
    have hψ0 : psi3 x ≠ 0 := by
      intro h0; rw [h0, padicNorm.zero] at hψ; have := pow_pos hNx 4; linarith
    have hy0 : y ≠ 0 := by
      rintro rfl; rw [← heq, zero_pow two_ne_zero, padicNorm.zero] at hf
      have := pow_pos hNx 3; linarith
    obtain ⟨x', y', h', he, hx'⟩ := triple_some h hy0 hψ0
    have key : N x' * (N x ^ 4 / 3) ^ 2 = N x ^ 9 := by
      rw [← hψ, ← hφ, ← N_pow, ← padicNorm.mul, hx']
    have hgain : N x' = 9 * N x := by
      have h8 : 0 < N x ^ 8 := pow_pos hNx 8
      have : N x ^ 8 * (N x' - 9 * N x) = 0 := by linear_combination 9 * key
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    refine ⟨x', y', h', he, ?_, fun _ => hgain⟩
    rw [max_eq_right hbig, hgain]
  · replace hbig := not_le.mp hbig
    obtain ⟨hN9, hf, hψ, hφ⟩ := small_case heq hx0 hbig
    have hψ0 : psi3 x ≠ 0 := by
      intro h0; rw [h0, padicNorm.zero] at hψ; linarith [div_pos hNx (by norm_num : (0:ℚ) < 243)]
    have hy0 : y ≠ 0 := by
      rintro rfl; rw [← heq, zero_pow two_ne_zero, padicNorm.zero] at hf; norm_num at hf
    obtain ⟨x', y', h', he, hx'⟩ := triple_some h hy0 hψ0
    have key : N x' * (N x / 243) ^ 2 = 3⁻¹ ^ 12 := by
      rw [← hψ, ← hφ, ← N_pow, ← padicNorm.mul, hx']
    refine ⟨x', y', h', he, ?_, fun h1 => absurd h1 (not_le.mpr hbig)⟩
    rw [max_eq_left hbig.le]
    by_contra hlt
    replace hlt := not_le.mp hlt
    have hc : 0 < (N x / 243) ^ 2 := by positivity
    have h1 : N x' * (N x / 243) ^ 2 < 9 * (N x / 243) ^ 2 := by nlinarith
    have h2 : 9 * (N x / 243) ^ 2 ≤ 3⁻¹ ^ 12 := by
      have : N x ^ 2 ≤ 9⁻¹ ^ 2 := pow_le_pow_left₀ hNx.le hN9 2
      norm_num at this ⊢; nlinarith
    linarith

/-- Exact valuation gain on the formal group: the 3-adic size of `x` grows by exactly `9`. -/
theorem formal_gain {x y : ℚ} (h : E.toAffine.Nonsingular x y) (hx : 1 ≤ N x) :
    ∃ (x' y' : ℚ) (h' : E.toAffine.Nonsingular x' y'),
      (3 : ℕ) • Point.some x y h = Point.some x' y' h' ∧ N x' = 9 * N x := by
  have hx0 : x ≠ 0 := by rintro rfl; rw [padicNorm.zero] at hx; norm_num at hx
  obtain ⟨x', y', h', he, -, hg⟩ := affine_triple h hx0
  exact ⟨x', y', h', he, hg hx⟩

/-- The rational 3-torsion of `E` is `{0, (0, 36), (0, −36)}`. -/
theorem three_torsion_iff {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    (3 : ℕ) • Point.some x y h = 0 ↔ x = 0 := by
  constructor
  · intro h3
    by_contra hx0
    obtain ⟨x', y', h', he, -⟩ := affine_triple h hx0
    rw [he] at h3
    exact Point.some_ne_zero h' h3
  · rintro rfl; exact triple_zero_abscissa h

/-! ## Termination -/

/-- `P` is `0` or has `‖x(P)‖ ≥ k`. -/
def Deep (k : ℚ) (P : Pt) : Prop :=
  ∀ (x y : ℚ) (h : E.toAffine.Nonsingular x y), P = Point.some x y h → k ≤ N x

theorem deep_triple {k : ℚ} {P : Pt} (hP : Deep k P) :
    Deep (9 * max 1 k) ((3 : ℕ) • P) := by
  intro x' y' h' he
  rcases P with _ | ⟨x, y, h⟩
  · change (3 : ℕ) • (0 : Pt) = _ at he
    rw [nsmul_zero] at he
    exact absurd he.symm (Point.some_ne_zero h')
  · by_cases hx0 : x = 0
    · subst hx0
      rw [triple_zero_abscissa h] at he
      exact absurd he.symm (Point.some_ne_zero h')
    · obtain ⟨x'', y'', h'', he', hb, -⟩ := affine_triple h hx0
      rw [he'] at he
      have hxx : x'' = x' := ((Point.some.injEq _ _ _ _ _ _).mp he).1
      rw [← hxx]
      have := hP x y h rfl
      calc 9 * max 1 k ≤ 9 * max 1 (N x) := by gcongr
        _ ≤ N x'' := hb

theorem deep_pow (n : ℕ) (Q : Pt) : Deep (9 ^ (n + 1)) ((3 ^ (n + 1) : ℕ) • Q) := by
  induction n with
  | zero =>
    have := deep_triple (k := 0) (P := Q) (by intro x y h _; exact padicNorm.nonneg x)
    simpa using this
  | succ n ih =>
    have := deep_triple ih
    rw [max_eq_right (one_le_pow₀ (by norm_num)), ← pow_succ', ← mul_nsmul,
      ← pow_succ] at this
    exact this

/-- Rational-coordinate form: if `R = 3ⁿ Q` is affine, `9ⁿ` divides the denominator of `x(R)`. -/
theorem den_of_three_pow (n : ℕ) {x y : ℚ} {h : E.toAffine.Nonsingular x y} {Q : Pt}
    (hR : Point.some x y h = (3 ^ n : ℕ) • Q) : 9 ^ n ∣ x.den := by
  rcases n with _ | n
  · simp
  have hk := deep_pow n Q x y h hR.symm
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [padicNorm.zero] at hk; have := pow_pos (by norm_num : (0:ℚ) < 9) (n + 1)
    linarith
  rw [N_eq_zpow hx0, show (9 : ℚ) ^ (n + 1) = 3 ^ ((2 * (n + 1) : ℕ) : ℤ) by
    rw [zpow_natCast, pow_mul]; norm_num] at hk
  have hv := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 3)).mp hk
  rw [padicValRat_def] at hv
  have hden : 2 * (n + 1) ≤ padicValNat 3 x.den := by omega
  rw [show (9 : ℕ) ^ (n + 1) = 3 ^ (2 * (n + 1)) by rw [pow_mul]; norm_num]
  exact (pow_dvd_pow 3 hden).trans pow_padicValNat_dvd

/-- Termination: no nonzero rational point of `E` is divisible by every power of 3. -/
theorem divisible_eq_zero (R : Pt) (hR : ∀ n : ℕ, ∃ Q : Pt, R = (3 ^ (n + 1) : ℕ) • Q) :
    R = 0 := by
  rcases R with _ | ⟨x, y, h⟩
  · rfl
  · exfalso
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (N x) (by norm_num : (1 : ℚ) < 9)
    obtain ⟨Q, hQ⟩ := hR n
    have := deep_pow n Q x y h hQ.symm
    have : (9 : ℚ) ^ n ≤ 9 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    linarith

/-! ## The open cover statement and its consequences -/

/-- Weak Mordell–Weil for `[3]`, `E(ℚ) = 3E(ℚ) + E(ℚ)[3]`: the 3-divisibility that a complete
3-isogeny descent supplies. Proved as `RatioThreeDescent.weak3`. -/
def Weak3 : Prop := ∀ P : Pt, ∃ Q t : Pt, (3 : ℕ) • t = 0 ∧ P = (3 : ℕ) • Q + t

theorem torsion_of_weak3 (hW : Weak3) (P : Pt) : (3 : ℕ) • P = 0 := by
  obtain ⟨Q₁, t, ht, hP⟩ := hW P
  have hdiv : ∀ n : ℕ, ∃ Q : Pt, P - t = (3 ^ (n + 1) : ℕ) • Q := by
    intro n
    induction n with
    | zero => exact ⟨Q₁, by rw [hP]; simp⟩
    | succ n ih =>
      obtain ⟨Q, hQ⟩ := ih
      obtain ⟨Q', t', ht', hQ'⟩ := hW Q
      refine ⟨Q', ?_⟩
      rw [hQ, hQ', nsmul_add, ← mul_nsmul', ← pow_succ, pow_succ 3 n, mul_nsmul' t', ht',
        nsmul_zero, add_zero]
  have := divisible_eq_zero (P - t) hdiv
  rw [sub_eq_zero.mp this, ht]

/-- With termination proved, `Weak3` says exactly that `E(ℚ)` is its 3-torsion
`{0, (0, 36), (0, −36)}` (`three_torsion_iff`). -/
theorem weak3_iff : Weak3 ↔ ∀ P : Pt, (3 : ℕ) • P = 0 :=
  ⟨torsion_of_weak3, fun h P => ⟨0, P, h P, by rw [nsmul_zero, zero_add]⟩⟩

/-- Under `Weak3`, `Y² = X³ + (3X + 36)²` has no rational point with `X > 0`. -/
theorem not_positivePoint (hW : Weak3) : ¬ RectangleQuotient.PositivePoint 3 1 := by
  rw [RatioThreeExclusion.positivePoint_three_one]
  rintro ⟨X, Y, hX, hXY⟩
  have h := nonsingular_of (x := X) (y := Y) (by simp only [f]; linear_combination hXY)
  have := (three_torsion_iff h).mp (torsion_of_weak3 hW _)
  linarith

/-- Under `Weak3`, perpendicular gap ratio 3 is excluded in every sorted rational grid, both
orientations. -/
theorem grid_ratio_three_of_weak3 (hW : Weak3) {x : ResearchClaims.Grid ℚ}
    (hx : ResearchClaims.SortedRootGrid x) {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    x k 0 ^ 3 - x i 0 ^ 3 ≠ 3 * (x 0 l ^ 3 - x 0 j ^ 3) ∧
      x 0 l ^ 3 - x 0 j ^ 3 ≠ 3 * (x k 0 ^ 3 - x i 0 ^ 3) :=
  RatioThreeExclusion.grid_ratio_three' (not_positivePoint hW) hx hik hjl

end OMA.SemiMagicCubes.RatioThreeTripling

#print axioms OMA.SemiMagicCubes.RatioThreeTripling.triple_some
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.triple_zero_abscissa
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.big_case
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.no_valuation_one
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.small_case
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.affine_triple
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.formal_gain
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.three_torsion_iff
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.deep_pow
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.den_of_three_pow
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.divisible_eq_zero
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.torsion_of_weak3
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.weak3_iff
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.not_positivePoint
#print axioms OMA.SemiMagicCubes.RatioThreeTripling.grid_ratio_three_of_weak3
