import ExclusiveDiagonalWeakTwo

/-! # The 2-descent map on `E : y² = x³ + 784`, and `Weak2` from its image

`L = ℚ[X]/(X³ + 784) = ℚ(θ)`, `θ³ = −784`, is a field: `X³ + 784` has no rational root
(`ExclusiveDiagonalTorsion.no_cube`). Let `dval O = 1` and `dval (x, y) = x − θ`, which is never
`0` (`dval_ne`). This file proves, with no hypothesis:

* `dval_hom`: for all `P, Q ∈ E(ℚ)`, `dval P · dval Q · dval (P + Q)` is a square in `L`, so
  `P ↦ [dval P] ∈ L*/L*²` is a homomorphism. For three collinear points,
  `∏ (xᵢ − θ) = (λθ + ν)²`: the identity `X³ + 784 − (λX + ν)² = ∏ (X − xᵢ)` is evaluated at
  `θ` (`line_sq`). The identity, opposite points (Mathlib's `add_of_Y_eq`) and doubling (the
  tangent case of `add_some`) are all covered.
* `exact_two`: if `dval P` is a square, then `P ∈ 2E(ℚ)`. Write the square root as
  `a₀ + a₁θ + a₂θ²` (`coords`), compare coefficients (`indep`, via
  `AdjoinRoot.mk_eq_zero` and degrees) and apply `ExclusiveDiagonalWeakTwo.halve`.
* `weak2_of_image`: if for every `P` either `dval P` or `dval P · dval G` is a square, then
  `Weak2`. Translation by `G` is `dval_hom` applied to `P` and `−G`.
* `not_781_of_image`: the class `(7,1,8)` is excluded from this image bound and `ReductionHom` at
  11, 17, 23 and 71.

The image bound itself (the 2-Selmer group of `L`) is not proved here. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwoTranslation

open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalTorsion Polynomial

/-- `X³ + 784`. -/
noncomputable def fθ : ℚ[X] := X ^ 3 + C 784

theorem fθ_natDegree : fθ.natDegree = 3 := by unfold fθ; compute_degree!

theorem fθ_monic : fθ.Monic := by unfold fθ; monicity!

theorem fθ_irr : Irreducible fθ := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [fθ_natDegree]; decide)
  intro x hx
  simp only [fθ, IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
  exact no_cube (x := x) (Or.inl rfl) (by linear_combination hx)

instance : Fact (Irreducible fθ) := ⟨fθ_irr⟩

/-- `L = ℚ(θ)`. -/
abbrev L := AdjoinRoot fθ

/-- `θ`, a root of `X³ + 784`. -/
noncomputable def θ : L := AdjoinRoot.root fθ

/-- The embedding `ℚ → L`. -/
noncomputable abbrev ι : ℚ →+* L := AdjoinRoot.of fθ

theorem hθ : θ ^ 3 = -784 := by
  have h : AdjoinRoot.mk fθ (X ^ 3 + C 784) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_ofNat] at h
  rw [θ]; linear_combination h

theorem mk_quad (a0 a1 a2 : ℚ) :
    AdjoinRoot.mk fθ (C a0 + C a1 * X + C a2 * X ^ 2) = ι a0 + ι a1 * θ + ι a2 * θ ^ 2 := by
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, θ]

/-- `1, θ, θ²` are linearly independent over `ℚ`. -/
theorem indep {a0 a1 a2 : ℚ} (h : ι a0 + ι a1 * θ + ι a2 * θ ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  rw [← mk_quad, AdjoinRoot.mk_eq_zero] at h
  have h0 : C a0 + C a1 * X + C a2 * X ^ 2 = 0 := by
    apply eq_zero_of_dvd_of_degree_lt h
    have h1 : (C a0 + C a1 * X + C a2 * X ^ 2).degree ≤ 2 := by compute_degree
    have h2 : fθ.degree = 3 := by unfold fθ; compute_degree!
    rw [h2]
    exact lt_of_le_of_lt h1 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (coeff · 0) h0; simpa using this
  · have := congrArg (coeff · 1) h0; simpa using this
  · have := congrArg (coeff · 2) h0; simpa using this

/-- Every element of `L` is `a₀ + a₁θ + a₂θ²`. -/
theorem coords (w : L) : ∃ a0 a1 a2 : ℚ, w = ι a0 + ι a1 * θ + ι a2 * θ ^ 2 := by
  induction w using AdjoinRoot.induction_on with
  | ih p =>
    set r := p %ₘ fθ with hr
    have hpr : AdjoinRoot.mk fθ p = AdjoinRoot.mk fθ r := by
      rw [AdjoinRoot.mk_eq_mk]
      exact ⟨p /ₘ fθ, by rw [hr]; linear_combination (modByMonic_add_div p fθ).symm⟩
    have hdeg : r.natDegree < 3 := by
      have := degree_modByMonic_lt p fθ_monic
      rw [← hr] at this
      by_cases r0 : r = 0
      · rw [r0]; simp
      · rw [degree_eq_natDegree r0, degree_eq_natDegree fθ_monic.ne_zero, fθ_natDegree] at this
        exact_mod_cast this
    refine ⟨r.coeff 0, r.coeff 1, r.coeff 2, ?_⟩
    have hsum := as_sum_range' r 3 hdeg
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← C_mul_X_pow_eq_monomial,
      pow_zero, mul_one, pow_one] at hsum
    rw [hpr, ← mk_quad]
    exact congrArg _ hsum

theorem sub_ne (x : ℚ) : ι x - θ ≠ 0 := by
  intro h
  have := indep (a0 := x) (a1 := -1) (a2 := 0) (by rw [map_neg, map_one, map_zero]; linear_combination h)
  norm_num at this

/-- **The line identity.** For the line through two points of `E` with slope `l`, the product of
`xᵢ − θ` over the three points is `(lθ + ν)²`. -/
theorem line_sq {R : Type*} [CommRing R] {θ' x1 y1 x2 l : R} (hθ' : θ' ^ 3 = -784)
    (hA : 2 * l * (y1 - l * x1) + (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2)) = 0)
    (hB : (y1 - l * x1) ^ 2 - 784 - x1 * x2 * (l ^ 2 - x1 - x2) = 0) :
    (x1 - θ') * (x2 - θ') * ((l ^ 2 - x1 - x2) - θ') = (l * θ' + (y1 - l * x1)) ^ 2 := by
  linear_combination (-θ') * hA - hB - hθ'

/-- The value of the 2-descent map: `1` at `O`, `x − θ` at `(x, y)`. -/
noncomputable def dval : E.Point → L
  | .zero => 1
  | .some x _ _ => ι x - θ

@[simp] theorem dval_zero : dval 0 = 1 := rfl
@[simp] theorem dval_some {x y : ℚ} (h : E.Nonsingular x y) : dval (.some x y h) = ι x - θ := rfl

theorem dval_ne (P : E.Point) : dval P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact one_ne_zero
  · exact sub_ne x

/-- **The 2-descent map is a homomorphism into `L*/L*²`:** `dval P · dval Q · dval (P + Q)` is a
square for all `P, Q`, the identity, opposite points and doubling included. -/
theorem dval_hom (P Q : E.Point) : ∃ s : L, dval P * dval Q * dval (P + Q) = s ^ 2 := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · refine ⟨1, ?_⟩
    show dval 0 * dval 0 * dval (0 + 0) = 1 ^ 2
    rw [add_zero, dval_zero]; ring
  · refine ⟨ι x₂ - θ, ?_⟩
    show dval 0 * _ * dval (0 + _) = _
    rw [zero_add, dval_zero, dval_some]; ring
  · refine ⟨ι x₁ - θ, ?_⟩
    show _ * dval 0 * dval (_ + 0) = _
    rw [add_zero, dval_zero, dval_some]; ring
  have e1 := eqn h₁
  have e2 := eqn h₂
  by_cases hc : x₁ = x₂ ∧ y₁ = E.negY x₂ y₂
  · refine ⟨ι x₁ - θ, ?_⟩
    rw [Affine.Point.add_of_Y_eq hc.1 hc.2, dval_zero, dval_some, dval_some, hc.1]; ring
  rw [Affine.Point.add_some hc, dval_some, dval_some, dval_some]
  have hX : ∀ l : ℚ, E.addX x₁ x₂ l = l ^ 2 - x₁ - x₂ := fun l => by
    simp only [Affine.addX, curve_a₁, curve_a₂]; ring
  rw [hX]
  generalize hl : E.slope x₁ x₂ y₁ y₂ = l
  have key : y₂ = l * (x₂ - x₁) + y₁ ∧
      2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) + x₂ * (l ^ 2 - x₁ - x₂)) = 0 ∧
      (y₁ - l * x₁) ^ 2 - 784 - x₁ * x₂ * (l ^ 2 - x₁ - x₂) = 0 := by
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ = y₂ := by
        have h0 : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e1 - e2
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact absurd ⟨rfl, by rw [negY_E]; linarith⟩ hc
      subst hy
      have hy0 : y₁ ≠ 0 := fun h => hc ⟨rfl, by rw [negY_E, h, neg_zero]⟩
      have hs : l * (2 * y₁) = 3 * x₁ ^ 2 := by
        rw [← hl, Affine.slope_of_Y_ne rfl (fun h => hc ⟨rfl, h⟩), negY_E]
        simp only [curve_a₁, curve_a₂, curve_a₄, mul_zero, zero_mul, add_zero, sub_zero]
        rw [show y₁ - -y₁ = 2 * y₁ by ring, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy0)]
      refine ⟨by ring, by linear_combination hs, ?_⟩
      linear_combination e1 - x₁ * hs
    · have hs : l * (x₁ - x₂) = y₁ - y₂ := by
        rw [← hl, Affine.slope_of_X_ne hx]
        field_simp [sub_ne_zero.mpr hx]
      have hline : y₂ = l * (x₂ - x₁) + y₁ := by linear_combination hs
      have i1 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂))) * x₁ + ((y₁ - l * x₁) ^ 2 - 784 - x₁ * x₂ * (l ^ 2 - x₁ - x₂))
          = 0 := by linear_combination e1
      have i2 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂))) * x₂ + ((y₁ - l * x₁) ^ 2 - 784 - x₁ * x₂ * (l ^ 2 - x₁ - x₂))
          = 0 := by linear_combination e2 - (y₂ + l * (x₂ - x₁) + y₁) * hline
      have hA : 2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
        have h0 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
            x₂ * (l ^ 2 - x₁ - x₂))) * (x₁ - x₂) = 0 := by linear_combination i1 - i2
        exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hx)
      exact ⟨hline, hA, by linear_combination i1 - x₁ * hA⟩
  obtain ⟨-, hA, hB⟩ := key
  have hA' := congrArg ι hA
  have hB' := congrArg ι hB
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at hA' hB'
  refine ⟨ι l * θ + (ι y₁ - ι l * ι x₁), ?_⟩
  rw [map_sub, map_sub, map_pow]
  linear_combination line_sq hθ hA' hB'

theorem dval_neg (P : E.Point) : dval (-P) = dval P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [Affine.Point.neg_some]; rfl

/-- **Exactness.** If `dval P` is a square in `L`, then `P ∈ 2E(ℚ)`. -/
theorem exact_two (P : E.Point) (hs : ∃ s : L, dval P = s ^ 2) :
    ∃ R : E.Point, P = (2 : ℕ) • R := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, (nsmul_zero 2).symm⟩
  obtain ⟨w, hw⟩ := hs
  rw [dval_some] at hw
  obtain ⟨a0, a1, a2, ha⟩ := coords w
  rw [ha] at hw
  obtain ⟨e0, e1, e2⟩ := indep (a0 := a0 ^ 2 - 1568 * a1 * a2 - x)
    (a1 := 2 * a0 * a1 - 784 * a2 ^ 2 + 1) (a2 := a1 ^ 2 + 2 * a0 * a2) (by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
      linear_combination -hw - (2 * ι a1 * ι a2 + ι a2 ^ 2 * θ) * hθ)
  exact ExclusiveDiagonalWeakTwo.halve (u0 := a0) (u1 := a1) (u2 := a2) h (by linarith)
    (by linarith) (by linarith)

/-- **`Weak2` from the two-class image bound.** If for every rational point `dval P` or
`dval P · dval G` is a square in `L`, then `E(ℚ) = ℤG + 2E(ℚ)`. Translation by `G` is the
homomorphism property `dval_hom`. -/
theorem weak2_of_image (hI : ∀ P : E.Point, (∃ s : L, dval P = s ^ 2) ∨
    (∃ s : L, dval P * dval G = s ^ 2)) : ExclusiveDiagonalKummer.Weak2 := by
  intro P
  rcases hI P with h0 | ⟨t, ht⟩
  · obtain ⟨R, hR⟩ := exact_two P h0
    exact ⟨0, R, by rw [hR]; simp⟩
  · obtain ⟨s, hs⟩ := dval_hom P (-G)
    rw [dval_neg] at hs
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact mul_ne_zero (dval_ne P) (dval_ne G) (by rw [ht]; ring)
    have hsq : ∃ r : L, dval (P + -G) = r ^ 2 := by
      refine ⟨s / t, ?_⟩
      rw [div_pow, eq_div_iff (pow_ne_zero 2 ht0), ← hs, ← ht]; ring
    obtain ⟨R, hR⟩ := exact_two _ hsq
    exact ⟨1, R, by rw [one_smul, ← hR]; abel⟩

/-- **`(7,1,8)` from the two-class image bound** and the four reduction maps. -/
theorem not_781_of_image (hI : ∀ P : E.Point, (∃ s : L, dval P = s ^ 2) ∨
    (∃ s : L, dval P * dval G = s ^ 2))
    (h11 : ReductionHom 11) (h17 : ReductionHom 17) (h23 : ReductionHom 23)
    (h71 : ReductionHom 71) {a b c w h P0 P1 P2 : ℕ} (hab : a < b) (hbc : b < c)
    (cop : a.Coprime w) (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3)
    (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) (hh : 0 < h) (q2 : 0 < P2)
    (e0 : b - a = h * (7 * P0 ^ 3)) (e1 : c - b = h * (1 * P1 ^ 3)) (e2 : c - a = h * (8 * P2 ^ 3))
    (c02 : Nat.Coprime (7 * P0 ^ 3) (8 * P2 ^ 3)) (c12 : Nat.Coprime (1 * P1 ^ 3) (8 * P2 ^ 3)) :
    False :=
  ExclusiveDiagonalTranslation.not_781_of_weak2 (weak2_of_image hI) h11 h17 h23 h71 hab hbc cop hb
    hc hh q2 e0 e1 e2 c02 c12

end OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwoTranslation

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwoTranslation.dval_hom
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwoTranslation.exact_two
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwoTranslation.weak2_of_image
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwoTranslation.not_781_of_image
