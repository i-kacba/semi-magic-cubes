import ConicSectionPlane

/-!
# No smooth real conic in the cube variety through a positive distinct point

`no_real_conic` discharges `ConicGridRigidity.no_conic_of_planeSections` for a smooth real conic
given by its rational parametrization. The nine root coordinates of the semi-magic square
(position `(i, j)` = row `i`, column `j` of the square) restricted to the conic are binary
quadratics `bq (x i j) s t`; the hypotheses are:

* `hX`: every point of the conic is semi-magic: each row cube sum equals each column cube sum;
* `hspan`: two of the nine forms are not proportional (implied by the conic spanning its plane);
* `hpos`, `hinj`: at the parameter `(s₀ : t₀)` of `P` the nine values are positive and distinct.

The proof applies `intersection_cases` at every intersection. A rank-one intersection propagates
through adjacent intersections (which share two proportional forms, impossible when all triple
determinants are nonzero) until all nine forms are proportional, contradicting `hspan`. So every
intersection satisfies `PlaneSection` for the dual form `Gver`, and `no_conic_of_planeSections`
applies with `ev` the evaluation at `P`.

The only step between this statement and an abstract smooth real projective conic `C ⊂ X` through
`P` is the classical rational parametrization of a smooth real conic with a real point by
`(s : t) ↦ (s², st, t²)` in suitable coordinates of its plane, with `P` the image of a real
parameter. It is not formalized here.
-/

namespace OMA.SemiMagicCubes.ConicSection

open OMA.SemiMagicCubes.ConicGridRigidity (PlaneSection no_conic_of_planeSections)

/-- Evaluation of linear forms at `P`. -/
def evAt (P : V3) : V3 →ₗ[ℝ] ℝ where
  toFun f := lf f P
  map_add' f g := lf_add_left f g P
  map_smul' r f := by simp only [lf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem evAt_apply (P f : V3) : evAt P f = lf f P := rfl

theorem cross_self (x : V3) : cross x x = 0 :=
  v3_ext (by simp only [cross, vec0, Pi.zero_apply]; ring)
    (by simp only [cross, vec1, Pi.zero_apply]; ring) (by simp only [cross, vec2, Pi.zero_apply]; ring)

theorem cross_swap {x y : V3} (h : cross x y = 0) : cross y x = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cross, vec0, vec1, vec2, Pi.zero_apply] at h0 h1 h2
  refine v3_ext ?_ ?_ ?_ <;> simp only [cross, vec0, vec1, vec2, Pi.zero_apply]
  · linear_combination -h0
  · linear_combination -h1
  · linear_combination -h2

theorem smul_of_cross {x g : V3} (hg : g ≠ 0) (h : cross x g = 0) :
    x = (lf x g / lf g g) • g := by
  have hL := (lf_self_pos hg).ne'
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cross, vec0, vec1, vec2, Pi.zero_apply] at h0 h1 h2
  refine v3_ext ?_ ?_ ?_ <;> simp only [Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hL] <;> simp only [lf]
  · linear_combination g 1 * h2 - g 2 * h1
  · linear_combination g 2 * h0 - g 0 * h2
  · linear_combination g 0 * h1 - g 1 * h0

theorem cross_smul_smul (μ ν : ℝ) (g : V3) : cross (μ • g) (ν • g) = 0 :=
  v3_ext (by simp only [cross, vec0, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring)
    (by simp only [cross, vec1, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring)
    (by simp only [cross, vec2, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring)

/-- Proportionality through a nonzero form is transitive. -/
theorem par_trans {x y z : V3} (hy : y ≠ 0) (h1 : cross x y = 0) (h2 : cross y z = 0) :
    cross x z = 0 := by
  rw [smul_of_cross hy h1, smul_of_cross hy (cross_swap h2)]
  exact cross_smul_smul _ _ _

/-- At a rank-three intersection no two forms are proportional. -/
theorem tripleNZ_pairs {a b c d : V3} (h : TripleNZ a b c d) :
    cross a b ≠ 0 ∧ cross a c ≠ 0 ∧ cross a d ≠ 0 ∧ cross b c ≠ 0 ∧ cross b d ≠ 0 ∧
      cross c d ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun e => h1 (det3_eq_zero_of_cross e c), fun e => h1 ?_, fun e => h2 ?_,
    fun e => h1 ?_, fun e => h2 ?_, fun e => h3 ?_⟩
  · rw [det3_swap23, det3_eq_zero_of_cross e b, neg_zero]
  · rw [det3_swap23, det3_eq_zero_of_cross e b, neg_zero]
  · rw [det3_cycle, det3_eq_zero_of_cross e a]
  · rw [det3_cycle, det3_eq_zero_of_cross e a]
  · rw [det3_cycle, det3_eq_zero_of_cross e a]

theorem fin_add11 : ∀ i : Fin 3, i + 1 + 1 = i + 2 := by decide
theorem fin_add12 : ∀ i : Fin 3, i + 1 + 2 = i := by decide
theorem fin_add21 : ∀ i : Fin 3, i + 2 + 1 = i := by decide
theorem fin_add22 : ∀ i : Fin 3, i + 2 + 2 = i + 1 := by decide
theorem fin_cover : ∀ i k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := by decide

/-- **No smooth real conic through a positive distinct point.** In the rational parametrization
of a smooth real conic, the nine root coordinates cannot be semi-magic at every point, not all
proportional, and positive and distinct at a real point. -/
theorem no_real_conic (x : Fin 3 → Fin 3 → V3)
    (hX : ∀ (i j : Fin 3) (s t : ℝ), ∑ k, bq (x i k) s t ^ 3 = ∑ k, bq (x k j) s t ^ 3)
    (hspan : ∃ i j k l, cross (x i j) (x k l) ≠ 0) (s₀ t₀ : ℝ)
    (hpos : ∀ i j, 0 < bq (x i j) s₀ t₀)
    (hinj : Function.Injective2 fun i j => bq (x i j) s₀ t₀) : False := by
  have hne : ∀ i j k l : Fin 3, (i, j) ≠ (k, l) → bq (x i j) s₀ t₀ ≠ bq (x k l) s₀ t₀ :=
    fun i j k l h e => h (Prod.ext_iff.mpr (@hinj i k j l e))
  have hnz : ∀ i j, x i j ≠ 0 := fun i j h0 => by
    have := hpos i j
    rw [h0] at this
    simp [bq] at this
  have hS : ∀ i j, OnConic (x i (j + 1)) (x i (j + 2)) (x (i + 1) j) (x (i + 2) j) := by
    intro i j s t
    have h := hX i j s t
    simp only [Fin.sum_univ_three] at h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith
  have d1 : ∀ i j : Fin 3, (i, j + 1) ≠ (i + 1, j) := by decide
  have d2 : ∀ i j : Fin 3, (i, j + 1) ≠ (i + 2, j) := by decide
  have d3 : ∀ i j : Fin 3, (i, j + 2) ≠ (i + 1, j) := by decide
  have d4 : ∀ i j : Fin 3, (i, j + 2) ≠ (i + 2, j) := by decide
  have hD : ∀ i j,
      (PlaneSection Gver (x i (j + 1)) (x i (j + 2)) (x (i + 1) j) (x (i + 2) j) ∧
        TripleNZ (x i (j + 1)) (x i (j + 2)) (x (i + 1) j) (x (i + 2) j)) ∨
      Rank1 (x i (j + 1)) (x i (j + 2)) (x (i + 1) j) (x (i + 2) j) := fun i j =>
    intersection_cases (hS i j) (hpos _ _) (hpos _ _) (hpos _ _) (hpos _ _)
      (hne _ _ _ _ (d1 i j)) (hne _ _ _ _ (d2 i j)) (hne _ _ _ _ (d3 i j)) (hne _ _ _ _ (d4 i j))
  -- A rank-one intersection forces all nine forms to be proportional.
  have hno1 : ∀ i j, ¬Rank1 (x i (j + 1)) (x i (j + 2)) (x (i + 1) j) (x (i + 2) j) := by
    intro i j h1
    obtain ⟨p_ab, p_ac, p_ad, p_bc, -, -⟩ := h1
    -- centre `(i+1, j+1)`: forms `x (i+1) (j+2), x (i+1) j, x (i+2) (j+1), x i (j+1)`
    have hA := hD (i + 1) (j + 1)
    simp only [fin_add11, fin_add12] at hA
    obtain ⟨-, -, A_ad, -, -, A_cd⟩ : Rank1 (x (i + 1) (j + 2)) (x (i + 1) j) (x (i + 2) (j + 1))
        (x i (j + 1)) := by
      rcases hA with ⟨-, hT⟩ | hR
      · exact absurd (cross_swap p_ac) (tripleNZ_pairs hT).2.2.2.2.1
      · exact hR
    -- centre `(i+1, j+2)`: forms `x (i+1) j, x (i+1) (j+1), x (i+2) (j+2), x i (j+2)`
    have hB := hD (i + 1) (j + 2)
    simp only [fin_add11, fin_add12, fin_add21, fin_add22] at hB
    obtain ⟨-, -, -, -, B_bd, B_cd⟩ : Rank1 (x (i + 1) j) (x (i + 1) (j + 1)) (x (i + 2) (j + 2))
        (x i (j + 2)) := by
      rcases hB with ⟨-, hT⟩ | hR
      · exact absurd (cross_swap p_bc) (tripleNZ_pairs hT).2.2.1
      · exact hR
    -- every form is proportional to `g = x i (j+1)`
    have g_i2 : cross (x i (j + 2)) (x i (j + 1)) = 0 := cross_swap p_ab
    have g_11 : cross (x (i + 1) (j + 1)) (x i (j + 1)) = 0 :=
      par_trans (hnz _ _) B_bd g_i2
    have g_21 : cross (x (i + 2) (j + 1)) (x i (j + 1)) = 0 := A_cd
    -- centre `(i, j+1)`: forms `x i (j+2), x i j, x (i+1) (j+1), x (i+2) (j+1)`
    have hC := hD i (j + 1)
    simp only [fin_add11, fin_add12] at hC
    obtain ⟨-, -, -, C_bc, -, -⟩ : Rank1 (x i (j + 2)) (x i j) (x (i + 1) (j + 1))
        (x (i + 2) (j + 1)) := by
      rcases hC with ⟨-, hT⟩ | hR
      · exact absurd (par_trans (hnz i (j + 1)) g_11 (cross_swap g_21))
          (tripleNZ_pairs hT).2.2.2.2.2
      · exact hR
    have hall : ∀ k l, cross (x k l) (x i (j + 1)) = 0 := by
      intro k l
      rcases fin_cover i k with rfl | rfl | rfl <;> rcases fin_cover j l with rfl | rfl | rfl
      · exact par_trans (hnz _ _) C_bc g_11
      · exact cross_self _
      · exact g_i2
      · exact cross_swap p_ac
      · exact g_11
      · exact A_ad
      · exact cross_swap p_ad
      · exact g_21
      · exact par_trans (hnz _ _) B_cd g_i2
    obtain ⟨k, l, k', l', hkl⟩ := hspan
    exact hkl (par_trans (hnz i (j + 1)) (hall k l) (cross_swap (hall k' l')))
  have hsec : ∀ i j, PlaneSection Gver (x i (j + 1)) (x i (j + 2)) (x (i + 1) j) (x (i + 2) j) :=
    fun i j => ((hD i j).resolve_right (hno1 i j)).1
  refine no_conic_of_planeSections Gver Gver_symm (evAt (ver s₀ t₀)) x
    (fun i j => by rw [evAt_apply, lf_ver]; exact hpos i j)
    (fun a₁ a₂ b₁ b₂ h => @hinj a₁ a₂ b₁ b₂ (by simpa only [evAt_apply, lf_ver] using h))
    (fun i j => by simpa only [evAt_apply, lf_ver] using hX i j s₀ t₀) hsec

end OMA.SemiMagicCubes.ConicSection

#print axioms OMA.SemiMagicCubes.ConicSection.no_real_conic
