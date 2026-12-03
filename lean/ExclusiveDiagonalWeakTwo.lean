import ExclusiveDiagonalTranslation

/-! # Toward `Weak2`: the 2-descent on `E : y² = x³ + 784`

`E` has no rational 2-torsion, so the 2-descent runs over the cubic field `L = ℚ(θ)` with
`θ³ = −784` (equivalently `ℚ(∛28)`). The map `P ↦ x(P) − θ ∈ L*/L*²` has kernel `2E(ℚ)`.
PARI data (exploratory, `exclusive_diagonal_weak_two.gp`):

* discriminant `−2²·3·7²`, integral basis `1, (θ² + 14θ + 28)/84, (−θ² + 7θ + 14)/42`;
* class group `ℤ/3` (odd, so ideal classes do not obstruct the descent modulo squares);
* unit group `±εᶻ` with `ε = −(θ² + 14θ + 28)/84`;
* `2 = 𝔭₂³` and `7 = 𝔭₇³` (totally ramified), `3 = 𝔭₃² 𝔭₃′`;
* `x − θ` is a square in `L` for `T`, `2G` and `4G`, and not for `G` or `3G`.

This file proves, with no hypothesis, the exactness half of the descent (`halve`). If
`x(P) − θ = (u₀ + u₁θ + u₂θ²)²`, then `P ∈ 2E(ℚ)`. The half-point is Cassels' formula:
`R = ((9u₀² − x)/2, −(3u₀(9u₀² − 3x)/2 − N(z)))` with `N(z) = u₀³ − 784u₁³ + 784²u₂³ + 2352u₀u₁u₂`,
and `2R = ±P`. The square condition is three rational equations in `u₀, u₁, u₂`. The two needed
identities hold modulo them after multiplying by `2u₀`; the cofactors come from an explicit
elimination (`exclusive_diagonal_weak_two.gp`). `u₀ = 0` means `P = ±T`, and `T = 2•(−T)`.

`Weak2` still needs the image bound `x − θ ∈ {1, −7 − θ}·L*²` and translation by `G`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwo

open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalTorsion

/-- `x` of the half point. -/
def xR (u0 u1 u2 : ℚ) : ℚ := (9 * u0 ^ 2 - (u0 ^ 2 - 1568 * u1 * u2)) / 2

/-- `y` of the half point. -/
def yR (u0 u1 u2 : ℚ) : ℚ := -(3 * u0 * (9 * u0 ^ 2 - 3 * (u0 ^ 2 - 1568 * u1 * u2)) / 2 -
  (u0 ^ 3 - 784 * u1 ^ 3 + 614656 * u2 ^ 3 + 2352 * u0 * u1 * u2))

theorem T_two : T = (2 : ℕ) • -T := by
  rw [two_nsmul, ← neg_add, T_add_T, neg_neg]

theorem negT_two : -T = (2 : ℕ) • T := by
  rw [two_nsmul, T_add_T]

/-- **2-descent exactness.** If `x − θ = (u₀ + u₁θ + u₂θ²)²` in `ℚ(θ)`, `θ³ = −784`, that is
`u₀² − 1568u₁u₂ = x`, `2u₀u₁ − 784u₂² = −1` and `u₁² + 2u₀u₂ = 0`, then `P = (x, y) ∈ 2E(ℚ)`. -/
theorem halve {x y u0 u1 u2 : ℚ} (h : E.Nonsingular x y)
    (h1 : u0 ^ 2 - 1568 * u1 * u2 = x) (h2 : 2 * u0 * u1 - 784 * u2 ^ 2 = -1)
    (h3 : u1 ^ 2 + 2 * u0 * u2 = 0) : ∃ R : E.Point, Affine.Point.some x y h = (2 : ℕ) • R := by
  subst h1
  have r2 : 2 * u0 * u1 - 784 * u2 ^ 2 + 1 = 0 := by linear_combination h2
  have e := eqn h
  by_cases hu0 : u0 = 0
  · subst hu0
    have hu1 : u1 = 0 := by
      have : u1 ^ 2 = 0 := by linear_combination h3
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst hu1
    have hy : (y - 28) * (y + 28) = 0 := by linear_combination e
    rcases mul_eq_zero.mp hy with h0 | h0
    · have : y = 28 := by linarith
      subst this
      exact ⟨-T, by rw [← T_two, T]; simp only [Affine.Point.some.injEq]; norm_num⟩
    · have : y = -28 := by linarith
      subst this
      refine ⟨T, ?_⟩
      rw [← negT_two, T, Affine.Point.neg_some]
      simp only [negY_E]
      norm_num
  have h2u : 2 * u0 ≠ 0 := mul_ne_zero (by norm_num) hu0
  have id1 : yR u0 u1 u2 ^ 2 = xR u0 u1 u2 ^ 3 + 784 := by
    have k : 2 * u0 * (yR u0 u1 u2 ^ 2 - xR u0 u1 u2 ^ 3 - 784) = 0 := by
      simp only [xR, yR]
      linear_combination (25088*u1*u0^4 + (-4917248*u2^2 - 6272)*u0^3 + 12293120*u2*u1^2*u0^2 + (1229312*u1^4 - 2891341824*u2^3*u1)*u0) * h3 + (12544*u2*u0^4 + (4917248*u2^2 + 3136)*u1*u0^2 + (-963780608*u2^4 - 1229312*u2^2 - 1568)*u0) * r2
    have := (mul_eq_zero.mp k).resolve_left h2u
    linear_combination this
  have id2 : 9 * xR u0 u1 u2 ^ 4 =
      4 * (xR u0 u1 u2 ^ 3 + 784) * (2 * xR u0 u1 u2 + (u0 ^ 2 - 1568 * u1 * u2)) := by
    have k : 2 * u0 * (9 * xR u0 u1 u2 ^ 4 -
        4 * (xR u0 u1 u2 ^ 3 + 784) * (2 * xR u0 u1 u2 + (u0 ^ 2 - 1568 * u1 * u2))) = 0 := by
      simp only [xR]
      linear_combination ((177020928*u2^2 - 225792)*u0^5 + 104088305664*u2^3*u1*u0^3 - 13600871940096*u2^5*u0^2 + 6800435970048*u2^4*u1^2*u0) * h3 + (451584*u2*u0^6 + (177020928*u2^2 + 112896)*u1*u0^4 + (-34696101888*u2^4 - 44255232*u2^2 - 56448)*u0^3) * r2
    have := (mul_eq_zero.mp k).resolve_left h2u
    linear_combination this
  have hR : E.Nonsingular (xR u0 u1 u2) (yR u0 u1 u2) := E_nonsing id1
  have hyR : yR u0 u1 u2 ≠ 0 := by
    intro h0
    rw [h0] at id1
    exact no_cube (x := xR u0 u1 u2) (Or.inl rfl) (by linear_combination -id1)
  have hneg : yR u0 u1 u2 ≠ E.negY (xR u0 u1 u2) (yR u0 u1 u2) := by
    rw [negY_E]; intro h'; apply hyR; linarith
  have hx2 : E.addX (xR u0 u1 u2) (xR u0 u1 u2)
      (E.slope (xR u0 u1 u2) (xR u0 u1 u2) (yR u0 u1 u2) (yR u0 u1 u2)) =
      u0 ^ 2 - 1568 * u1 * u2 := by
    rw [Affine.slope_of_Y_ne rfl hneg, negY_E]
    simp only [Affine.addX, curve_a₁, curve_a₂, curve_a₄, mul_zero, zero_mul, add_zero, sub_zero]
    rw [show yR u0 u1 u2 - -yR u0 u1 u2 = 2 * yR u0 u1 u2 by ring, div_pow,
      show (2 * yR u0 u1 u2) ^ 2 = 4 * yR u0 u1 u2 ^ 2 by ring, sub_sub, sub_eq_iff_eq_add,
      div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hyR))]
    linear_combination id2 - 4 * (2 * xR u0 u1 u2 + (u0 ^ 2 - 1568 * u1 * u2)) * id1
  have h2R : (2 : ℕ) • Affine.Point.some _ _ hR = Affine.Point.some _ _
      (Affine.nonsingular_add hR hR (fun hc => hneg hc.2)) := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hneg]
  rcases (Affine.Point.X_eq_iff (h₁ := Affine.nonsingular_add hR hR (fun hc => hneg hc.2))
    (h₂ := h)).mp hx2 with e2 | e2
  · exact ⟨_, by rw [h2R, e2]⟩
  · exact ⟨-Affine.Point.some _ _ hR, by rw [neg_nsmul, h2R, e2, neg_neg]⟩

end OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwo

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwo.halve
