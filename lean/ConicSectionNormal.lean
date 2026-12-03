import ConicSectionGlobal

/-!
# A smooth real conic given by its equation

`no_real_conic_of_equation` states the conic exclusion of `conic_exclusion.md` for a smooth real
conic presented in coordinates of its plane: the plane is `ℝ³` (projectively), the conic is
`Q(X) = Xᵀ A X = 0` for a symmetric `A` with `det A ≠ 0`, and the nine root coordinates are
linear forms `y i j` on the plane. The hypotheses are that every real point of the conic is
semi-magic, two root coordinates are not proportional, and at a real point `P` of the conic the
nine values are positive and distinct.

The proof builds the rational parametrization explicitly: with `v = A P`,
`e₂ = v - (Q v / (2 B(P, v))) P` is isotropic with `B(P, e₂) = B(P, v) > 0`,
`e₁ = (A P) × (A e₂)` is `B`-orthogonal to `P` and `e₂` with `Q(e₁) = -det A · B(P, v)² ≠ 0`, and
`s² P + st e₁ + t² r e₂` with `r = -Q(e₁)/(2B(P, v))` parametrizes the conic. In these
coordinates the root coordinates are binary quadratics and `no_real_conic` applies, with `P` the
image of `(1 : 0)`. The change of coordinates has determinant `r B(P, v)² ≠ 0`.
-/

namespace OMA.SemiMagicCubes.ConicSection

/-- The matrix with rows `A 0, A 1, A 2` applied to `X`. -/
def Mv (A : Fin 3 → V3) (X : V3) : V3 := ![lf (A 0) X, lf (A 1) X, lf (A 2) X]

/-- The bilinear form `Xᵀ A Y`. -/
def Bq (A : Fin 3 → V3) (X Y : V3) : ℝ := lf (Mv A X) Y

/-- The quadratic form `Xᵀ A X`. -/
def Qq (A : Fin 3 → V3) (X : V3) : ℝ := Bq A X X

/-- Coordinates of a linear form in the frame `p, q, w`. -/
def Tr (p q w f : V3) : V3 := ![lf f p, lf f q, lf f w]

variable {A : Fin 3 → V3}

theorem Bq_symm (hsym : ∀ i j, A i j = A j i) (X Y : V3) : Bq A X Y = Bq A Y X := by
  simp only [Bq, Mv, lf, vec0, vec1, vec2, hsym 1 0, hsym 2 0, hsym 2 1]; ring

theorem Bq_sub_right (X Y Z : V3) : Bq A X (Y - Z) = Bq A X Y - Bq A X Z := by
  simp only [Bq, lf_sub]

theorem Bq_smul_right (X Y : V3) (c : ℝ) : Bq A X (c • Y) = c * Bq A X Y := by
  simp only [Bq, lf_smul]

theorem Qq_smul (X : V3) (c : ℝ) : Qq A (c • X) = c ^ 2 * Qq A X := by
  simp only [Qq, Bq, Mv, lf, Pi.smul_apply, smul_eq_mul, vec0, vec1, vec2]; ring

theorem Qq_sub_smul (hsym : ∀ i j, A i j = A j i) (v P : V3) (c : ℝ) :
    Qq A (v - c • P) = Qq A v - 2 * c * Bq A P v + c ^ 2 * Qq A P := by
  simp only [Qq, Bq, Mv, lf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec0, vec1, vec2,
    hsym 1 0, hsym 2 0, hsym 2 1]
  ring

theorem Qq_param (hsym : ∀ i j, A i j = A j i) (p q w : V3) (α β γ : ℝ) :
    Qq A (α • p + β • q + γ • w) = α ^ 2 * Qq A p + β ^ 2 * Qq A q + γ ^ 2 * Qq A w +
      2 * α * β * Bq A p q + 2 * α * γ * Bq A p w + 2 * β * γ * Bq A q w := by
  simp only [Qq, Bq, Mv, lf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec0, vec1, vec2,
    hsym 1 0, hsym 2 0, hsym 2 1]
  ring

/-- `Q((A a) × (A b)) = det A · (Q(a) Q(b) - B(a, b)²)`. -/
theorem Qq_cross (hsym : ∀ i j, A i j = A j i) (a b : V3) :
    Qq A (cross (Mv A a) (Mv A b)) = det3 (A 0) (A 1) (A 2) * (Qq A a * Qq A b - Bq A a b ^ 2) := by
  simp only [Qq, Bq, Mv, lf, cross, det3, vec0, vec1, vec2, hsym 1 0, hsym 2 0, hsym 2 1]
  ring

theorem Bq_cross_left (a b : V3) : Bq A a (cross (Mv A a) (Mv A b)) = 0 := by
  simp only [Bq, lf_cross, det3_self12]

theorem Bq_cross_right (a b : V3) : Bq A b (cross (Mv A a) (Mv A b)) = 0 := by
  simp only [Bq, lf_cross, det3_self13]

theorem det3_e1 (hsym : ∀ i j, A i j = A j i) (a b : V3) :
    det3 a (cross (Mv A a) (Mv A b)) b = Bq A a b ^ 2 - Qq A a * Qq A b := by
  simp only [Qq, Bq, Mv, lf, cross, det3, vec0, vec1, vec2, hsym 1 0, hsym 2 0, hsym 2 1]
  ring

theorem det3_Tr (p q w u v z : V3) :
    det3 (Tr p q w u) (Tr p q w v) (Tr p q w z) = det3 u v z * det3 p q w := by
  simp only [det3, Tr, lf, vec0, vec1, vec2]; ring

theorem det3_smul3 (x y z : V3) (c : ℝ) : det3 x y (c • z) = c * det3 x y z := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

theorem bq_Tr (p q w f : V3) (s t : ℝ) :
    bq (Tr p q w f) s t = lf f (s ^ 2 • p + (s * t) • q + t ^ 2 • w) := by
  simp only [bq, Tr, lf, vec0, vec1, vec2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem bq_Tr_one_zero (p q w f : V3) : bq (Tr p q w f) 1 0 = lf f p := by
  simp only [bq, Tr, vec0, vec1, vec2]; ring

theorem Mv_ne_zero (hdet : det3 (A 0) (A 1) (A 2) ≠ 0) {P : V3} (hP : P ≠ 0) : Mv A P ≠ 0 := by
  intro h
  apply hP
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Mv, vec0, vec1, vec2, Pi.zero_apply] at h0 h1 h2
  have k0 : det3 (A 0) (A 1) (A 2) * P 0 = 0 := by
    simp only [lf] at h0 h1 h2
    simp only [det3]
    linear_combination (A 1 1 * A 2 2 - A 1 2 * A 2 1) * h0 +
      (A 2 1 * A 0 2 - A 2 2 * A 0 1) * h1 + (A 0 1 * A 1 2 - A 0 2 * A 1 1) * h2
  have k1 : det3 (A 0) (A 1) (A 2) * P 1 = 0 := by
    simp only [lf] at h0 h1 h2
    simp only [det3]
    linear_combination (A 1 2 * A 2 0 - A 1 0 * A 2 2) * h0 +
      (A 2 2 * A 0 0 - A 2 0 * A 0 2) * h1 + (A 0 2 * A 1 0 - A 0 0 * A 1 2) * h2
  have k2 : det3 (A 0) (A 1) (A 2) * P 2 = 0 := by
    simp only [lf] at h0 h1 h2
    simp only [det3]
    linear_combination (A 1 0 * A 2 1 - A 1 1 * A 2 0) * h0 +
      (A 2 0 * A 0 1 - A 2 1 * A 0 0) * h1 + (A 0 0 * A 1 1 - A 0 1 * A 1 0) * h2
  exact v3_ext ((mul_eq_zero.mp k0).resolve_left hdet) ((mul_eq_zero.mp k1).resolve_left hdet)
    ((mul_eq_zero.mp k2).resolve_left hdet)

/-- **No smooth real conic through a positive distinct point**, for a conic given by its equation
`Xᵀ A X = 0` (`A` symmetric, `det A ≠ 0`) in coordinates of its plane, with the nine root
coordinates `y i j` linear forms on the plane. -/
theorem no_real_conic_of_equation (A : Fin 3 → V3) (hsym : ∀ i j, A i j = A j i)
    (hdet : det3 (A 0) (A 1) (A 2) ≠ 0) (y : Fin 3 → Fin 3 → V3)
    (hX : ∀ (i j : Fin 3) (X : V3), Qq A X = 0 →
      ∑ k, lf (y i k) X ^ 3 = ∑ k, lf (y k j) X ^ 3)
    (hspan : ∃ i j k l, cross (y i j) (y k l) ≠ 0) (P : V3) (hP : Qq A P = 0)
    (hpos : ∀ i j, 0 < lf (y i j) P) (hinj : Function.Injective2 fun i j => lf (y i j) P) :
    False := by
  have hP0 : P ≠ 0 := fun h => by
    have := hpos 0 0
    rw [h] at this
    simp [lf] at this
  have hPP : Bq A P P = 0 := hP
  have hBv : 0 < Bq A P (Mv A P) := lf_self_pos (Mv_ne_zero hdet hP0)
  have h2B : 2 * Bq A P (Mv A P) ≠ 0 := mul_ne_zero two_ne_zero hBv.ne'
  obtain ⟨e2, he2⟩ : ∃ e2 : V3,
      e2 = Mv A P - (Qq A (Mv A P) / (2 * Bq A P (Mv A P))) • P := ⟨_, rfl⟩
  have hQe2 : Qq A e2 = 0 := by
    have hc : Qq A (Mv A P) / (2 * Bq A P (Mv A P)) * (2 * Bq A P (Mv A P)) = Qq A (Mv A P) :=
      div_mul_cancel₀ _ h2B
    rw [he2, Qq_sub_smul hsym, hP]
    linear_combination -hc
  have hBe2 : Bq A P e2 = Bq A P (Mv A P) := by
    rw [he2, Bq_sub_right, Bq_smul_right, hPP, mul_zero, sub_zero]
  obtain ⟨e1, he1⟩ : ∃ e1 : V3, e1 = cross (Mv A P) (Mv A e2) := ⟨_, rfl⟩
  have hQe1 : Qq A e1 = -(det3 (A 0) (A 1) (A 2) * Bq A P (Mv A P) ^ 2) := by
    rw [he1, Qq_cross hsym, hP, hQe2, hBe2]; ring
  have hQe1ne : Qq A e1 ≠ 0 := by
    rw [hQe1]; exact neg_ne_zero.mpr (mul_ne_zero hdet (pow_ne_zero 2 hBv.ne'))
  have hB1 : Bq A P e1 = 0 := by rw [he1]; exact Bq_cross_left P e2
  have hB12 : Bq A e1 e2 = 0 := by rw [Bq_symm hsym, he1]; exact Bq_cross_right P e2
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = -(Qq A e1) / (2 * Bq A P (Mv A P)) := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero (neg_ne_zero.mpr hQe1ne) h2B
  have hrB : r * (2 * Bq A P (Mv A P)) = -(Qq A e1) := by rw [hr]; exact div_mul_cancel₀ _ h2B
  -- the parametrization `s² P + st e₁ + t² r e₂` of the conic
  have hφ : ∀ s t : ℝ, Qq A (s ^ 2 • P + (s * t) • e1 + t ^ 2 • (r • e2)) = 0 := by
    intro s t
    simp only [Qq_param hsym, Qq_smul, Bq_smul_right, hP, hQe2, hB1, hB12, hBe2]
    linear_combination (s ^ 2 * t ^ 2) * hrB
  have hT : det3 P e1 (r • e2) ≠ 0 := by
    rw [det3_smul3, he1, det3_e1 hsym, hP, hQe2, hBe2]
    exact mul_ne_zero hr0 (by rw [zero_mul, sub_zero]; exact pow_ne_zero 2 hBv.ne')
  refine no_real_conic (fun i j => Tr P e1 (r • e2) (y i j)) (fun i j s t => ?_) ?_ 1 0
    (fun i j => ?_) ?_
  · show ∑ k, bq (Tr P e1 (r • e2) (y i k)) s t ^ 3 = ∑ k, bq (Tr P e1 (r • e2) (y k j)) s t ^ 3
    simp only [bq_Tr]
    exact hX i j _ (hφ s t)
  · obtain ⟨i, j, k, l, h⟩ := hspan
    refine ⟨i, j, k, l, fun hc => h ?_⟩
    have hc' : cross (Tr P e1 (r • e2) (y i j)) (Tr P e1 (r • e2) (y k l)) = 0 := hc
    have h1 := det3_eq_zero_of_cross hc' (Tr P e1 (r • e2) (cross (y i j) (y k l)))
    rw [det3_Tr, det3_cross_self] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_right hT
    by_contra hne
    exact (lf_self_pos hne).ne' h2
  · show 0 < bq (Tr P e1 (r • e2) (y i j)) 1 0
    rw [bq_Tr_one_zero]; exact hpos i j
  · intro a₁ a₂ b₁ b₂ h
    have h' : bq (Tr P e1 (r • e2) (y a₁ b₁)) 1 0 = bq (Tr P e1 (r • e2) (y a₂ b₂)) 1 0 := h
    rw [bq_Tr_one_zero, bq_Tr_one_zero] at h'
    exact @hinj a₁ a₂ b₁ b₂ h'

end OMA.SemiMagicCubes.ConicSection

#print axioms OMA.SemiMagicCubes.ConicSection.Qq_cross
#print axioms OMA.SemiMagicCubes.ConicSection.no_real_conic_of_equation
