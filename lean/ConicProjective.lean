import ConicSingular

/-!
# No plane curve of degree two through a positive distinct grid

`no_plane_quadric` is the complete form of the conic exclusion of `conic_exclusion.md`.

* The plane: a plane of `P⁸` given by its linear embedding. In coordinates `X ∈ ℝ³` of the plane,
  the nine root coordinates are linear forms `y i j`, and `hemb` (three of them independent)
  says that the plane is embedded and not collapsed.
* The curve: `Q(X) = Xᵀ A X = 0` for an arbitrary symmetric `A`: a smooth conic, a real line
  pair, a conjugate pair of complex lines, a double line, or (for `A = 0`) the whole plane.
* Containment in the cube variety is polynomial (scheme) containment: for every row `i` and
  column `j`, the cubic `Σₖ y_{ik}³ - Σₖ y_{kj}³` restricted to the plane is `Q · ℓ_{ij}`.
  This is stated as an identity of functions on `ℝ³`, which for polynomials over the infinite
  field `ℝ` is the identity of polynomials. For a conjugate line pair the curve has a single real
  point, so a condition on real points alone would be vacuous. The polynomial condition is the
  right one, and the proof uses the complex lines through that point (`singular_point_case`).
* The point: a real point `P` of the curve at which the nine coordinates are positive and
  pairwise distinct.

The smooth case is `no_real_conic_of_equation` and the degenerate cases are `singular_quadric`.
`conjugate_pair_real_locus` records that the real locus of `X₁² + X₂² = 0` is the single
point `(1 : 0 : 0)`.
-/

namespace OMA.SemiMagicCubes.ConicSection

/-- **No plane curve of degree two (and no plane) through a positive distinct grid.** -/
theorem no_plane_quadric (A : Fin 3 → V3) (hsym : ∀ i j, A i j = A j i)
    (y : Fin 3 → Fin 3 → V3) (hemb : ∃ i j k l m o, det3 (y i j) (y k l) (y m o) ≠ 0)
    (hdiv : ∀ i j, ∃ ℓ : V3, ∀ X : V3,
      ∑ k, lf (y i k) X ^ 3 - ∑ k, lf (y k j) X ^ 3 = Qq A X * lf ℓ X)
    (P : V3) (hP : Qq A P = 0) (hpos : ∀ i j, 0 < lf (y i j) P)
    (hinj : Function.Injective2 fun i j => lf (y i j) P) : False := by
  by_cases hdet : det3 (A 0) (A 1) (A 2) = 0
  · exact singular_quadric hsym hdet y hemb hdiv hP hpos hinj
  · refine no_real_conic_of_equation A hsym hdet y (fun i j X hX => ?_) ?_ P hP hpos hinj
    · obtain ⟨ℓ, hℓ⟩ := hdiv i j
      have := hℓ X
      rw [hX, zero_mul, sub_eq_zero] at this
      exact this
    · obtain ⟨i, j, k, l, m, o, h⟩ := hemb
      exact ⟨i, j, k, l, fun hc => h (det3_eq_zero_of_cross hc _)⟩

/-- The conjugate pair `X₁² + X₂² = 0` has the single real point `(1 : 0 : 0)`. -/
theorem conjugate_pair_real_locus (X : V3) :
    Qq ![![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] X = 0 ↔ X 1 = 0 ∧ X 2 = 0 := by
  have r0 : (![![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → V3) 0 = ![0, 0, 0] := rfl
  have r1 : (![![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → V3) 1 = ![0, 1, 0] := rfl
  have r2 : (![![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → V3) 2 = ![0, 0, 1] := rfl
  simp only [Qq, Bq, Mv, lf, r0, r1, r2, vec0, vec1, vec2]
  constructor
  · intro h
    have h1 : X 1 * X 1 = 0 := by nlinarith [mul_self_nonneg (X 1), mul_self_nonneg (X 2)]
    have h2 : X 2 * X 2 = 0 := by nlinarith [mul_self_nonneg (X 1), mul_self_nonneg (X 2)]
    exact ⟨mul_self_eq_zero.mp h1, mul_self_eq_zero.mp h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

end OMA.SemiMagicCubes.ConicSection

#print axioms OMA.SemiMagicCubes.ConicSection.no_plane_quadric
#print axioms OMA.SemiMagicCubes.ConicSection.conjugate_pair_real_locus
