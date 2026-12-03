import Mathlib

/-! Algebra for divisors of the full root fourfold. The geometric inputs are in the note. -/
namespace OMA.SemiMagicCubes.WholeSquarePhysicalDivisors

open scoped BigOperators

/-- In the four additive gap coordinates, at least one forgetting map is injective
on the hyperplane with nonzero normal `n`. -/
theorem some_forgetting_injective {K : Type*} [Field K] (n : Fin 4 → K) (hn : n ≠ 0) :
    ∃ i : Fin 4, ∀ v : Fin 4 → K, (∑ j, n j * v j) = 0 →
      (∀ j, j ≠ i → v j = 0) → v = 0 := by
  have h : ∃ i, n i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  intro v hv hrest
  have hsum : (∑ j, n j * v j) = n i * v i :=
    Finset.sum_eq_single i (fun j _ hji => by rw [hrest j hji, mul_zero]) (by simp)
  rw [hsum] at hv
  have hvi := (mul_eq_zero.mp hv).resolve_left hi
  funext j
  by_cases hji : j = i
  · simpa [hji] using hvi
  · exact hrest j hji

/-- Intersecting a putative relation between a Fermat-surface line and its
hyperplane class with the hyperplane and with the line. -/
theorem rectangle_line_nontorsion (n a : ℤ)
    (hH : n = 3 * a) (hline : -n = a) : n = 0 := by
  omega

theorem adjunction_budget (d m H E : ℤ) (hm : 0 ≤ m) (hcap : 2*m ≤ d+1) :
    0 ≤ d+1-2*m ∧ 0 < m+1 ∧
      (d+3)*H - (m+1)*E = (d+1-2*m)*H + (m+1)*(2*H-E) := by
  refine ⟨by omega, by omega, ?_⟩
  ring

/-- One specialization separates the six generic cross-ratio transforms. -/
theorem generic_cross_ratio_test :
    ([3, 1/3, -2, -1/2, 3/2, 2/3] : List ℚ).Nodup := by
  norm_num [List.nodup_cons]

theorem positive_double_transposition {l t : ℝ} (hl : 1 < l) (ht : 0 < t) :
    0 < l/t ∧ -(t+l)/(t+1) < 0 ∧ -l*(t+1)/(t+l) < 0 := by
  have hl0 : 0 < l := by linarith
  refine ⟨by positivity, div_neg_of_neg_of_pos ?_ (by positivity),
    div_neg_of_neg_of_pos ?_ (by positivity)⟩
  · linarith
  · exact mul_neg_of_neg_of_pos (by linarith) (by positivity)

theorem reciprocal_row {K : Type*} [Field K] {x y z u v : K}
    (hx : x ≠ 0) (hy : y^3 = x^3+u^3) (hz : z^3 = x^3+v^3) :
    (u*v/x)^3*x^3 = u^3*v^3 ∧
    (u*z/x)^3 = (u*v/x)^3+u^3 ∧
    (v*y/x)^3 = (u*v/x)^3+v^3 := by
  simp only [div_pow, mul_pow, hy, hz]
  have hx3 : x^3 ≠ 0 := pow_ne_zero _ hx
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hx3] <;> ring

theorem reciprocal_recover {K : Type*} [Field K] {x y z a b c d e : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : y^3 = x^3+d) (hxz : z^3 = x^3+e)
    (hab : b^3 = a^3+d) (hac : c^3 = a^3+e) (ha : a^3*x^3 = d*e) :
    let u := x*b/z
    let v := x*c/y
    u^3 = d ∧ v^3 = e ∧ (a*x)^3 = (u*v)^3 ∧
      b = u*z/x ∧ c = v*y/x := by
  dsimp only
  have hu : (x*b/z)^3 = d := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hz), mul_pow, hab, hxz]
    calc
      x^3*(a^3+d) = a^3*x^3 + d*x^3 := by ring
      _ = d*(x^3+e) := by rw [ha]; ring
  have hv : (x*c/y)^3 = e := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hy), mul_pow, hac, hxy]
    calc
      x^3*(a^3+e) = a^3*x^3 + e*x^3 := by ring
      _ = e*(x^3+d) := by rw [ha]; ring
  refine ⟨hu, hv, ?_, ?_, ?_⟩
  · rw [mul_pow, mul_pow, hu, hv, ha]
  · field_simp [hx, hz]
  · field_simp [hx, hy]

theorem no_rational_reciprocal {x y z a b c d e : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hb : b ≠ 0)
    (hxy : y^3 = x^3+d) (hxz : z^3 = x^3+e)
    (hab : b^3 = a^3+d) (hac : c^3 = a^3+e) (ha : a^3*x^3 = d*e) : False := by
  have hu := (reciprocal_recover hx hy hz hxy hxz hab hac ha).1
  have hu0 : x*b/z ≠ 0 := div_ne_zero (mul_ne_zero hx hb) hz
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) x (x*b/z) y hx hu0 hy
    (by rw [hu, hxy])

/-- Four points on the same elliptic curve recover the second row's scale. -/
theorem fermat_product_reconstruct {K : Type*} [Field K]
    {u v u' v' y z y' z' : K} (hu' : u' ≠ 0)
    (h : u*v' = v*u')
    (hy : y^3 = 1+u^3) (hz : z^3 = 1+v^3)
    (hy' : y'^3 = 1+u'^3) (hz' : z'^3 = 1+v'^3) :
    let s := u/u'
    s*v' = v ∧ (s*y')^3 = s^3+u^3 ∧ (s*z')^3 = s^3+v^3 ∧
      y^3 = 1+u^3 ∧ z^3 = 1+v^3 := by
  dsimp only
  have hs : (u/u')*u' = u := div_mul_cancel₀ _ hu'
  have ht : (u/u')*v' = v := by
    field_simp [hu']
    simpa [mul_comm u' v] using h
  refine ⟨ht, ?_, ?_, hy, hz⟩
  · rw [mul_pow, hy']
    calc
      (u/u')^3*(1+u'^3) = (u/u')^3+((u/u')*u')^3 := by ring
      _ = (u/u')^3+u^3 := by rw [hs]
  · rw [mul_pow, hz']
    calc
      (u/u')^3*(1+v'^3) = (u/u')^3+((u/u')*v')^3 := by ring
      _ = (u/u')^3+v^3 := by rw [ht]

def exampleValue (i j : Fin 3) : ℕ := (![2, 4, 20] : Fin 3 → ℕ) i +
  (![0, 1, 8] : Fin 3 → ℕ) j

theorem physical_reciprocal_example :
    (∀ i j, 0 < exampleValue i j) ∧
    Function.Injective (fun c : Fin 3 × Fin 3 => exampleValue c.1 c.2) ∧
    exampleValue 0 0 * exampleValue 1 0 =
      (exampleValue 0 1 - exampleValue 0 0) * (exampleValue 0 2 - exampleValue 0 0) := by
  decide

theorem fixed_shape_quotient_ages :
    (1 : ℚ)/3 + 1/3 + 1/3 = 1 ∧ (2 : ℚ)/3 + 2/3 + 2/3 = 2 := by norm_num

#print axioms some_forgetting_injective
#print axioms rectangle_line_nontorsion
#print axioms adjunction_budget
#print axioms generic_cross_ratio_test
#print axioms positive_double_transposition
#print axioms reciprocal_row
#print axioms reciprocal_recover
#print axioms no_rational_reciprocal
#print axioms fermat_product_reconstruct
#print axioms physical_reciprocal_example
#print axioms fixed_shape_quotient_ages

end OMA.SemiMagicCubes.WholeSquarePhysicalDivisors
