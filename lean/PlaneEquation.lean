import PlaneCubic
import ConicProjective

/-!
# Plane equations: from ideal containment to the plane exclusions

A plane of `P⁸` is the projectivization of a 3-dimensional linear subspace `W` of the root space
`ℝ⁹ = Fin 3 → Fin 3 → ℝ` (square layout). A basis of `W` is a linear injection
`φ : ℝ³ → ℝ⁹` (`frame`), and restricting a polynomial on `ℝ⁹` along `φ` gives a polynomial in
the plane coordinates (`restrict`, `eval_restrict`). A plane curve is a homogeneous polynomial `G`
in these coordinates. Its scheme-theoretic containment in the cube variety is the statement that
each restricted row-minus-column cubic lies in the principal ideal `(G)` (`Contained`). Nothing
about the real zero set of `G` is assumed or used.

* Basis change (`restrict_comp`, `contained_comp_iff`, `contained_frame_change`): replacing `φ`
  by `φ ∘ M` replaces `G` by its substitution `subst M G`, of the same degree, and the point `P`
  by `M⁻¹ P`; the hypotheses are equivalent and the point of `ℝ⁹` is the same.
* Degree reduction: in degree `3` each restricted cubic is a constant times `G`, in degree `≥ 4`
  it is zero, in degree `2` it is `G` times a linear form (`comp_mul`, `eval_deg1`,
  `eval_deg2`); in degree `1` it vanishes on the line, and in degree `0` a curve point forces
  `G = 0`.
* `no_plane_curve` and `no_plane_curve_subspace`: these hypotheses, with a point of the curve
  whose nine root coordinates are positive and pairwise distinct, are contradictory. Degrees
  `≥ 3` and `G = 0` use `no_plane_cubic_of_mem`, degree `2` uses `no_plane_quadric`, degree `1`
  uses the moment rigidity of `ConicSingular.lean`.
-/

namespace OMA.SemiMagicCubes.PlaneEquation

open MvPolynomial OMA.SemiMagicCubes.ConicSection

/-- The root space `ℝ⁹` in square layout. -/
abbrev R9 := Fin 3 → Fin 3 → ℝ

/-- The row-`i`-minus-column-`j` cube sum, a cubic form on `ℝ⁹`. -/
noncomputable def rcA (i j : Fin 3) : MvPolynomial (Fin 3 × Fin 3) ℝ :=
  ∑ k, X (i, k) ^ 3 - ∑ k, X (k, j) ^ 3

/-- The standard basis of `ℝ³`. -/
def ev (m : Fin 3) : Fin 3 → ℝ := fun k => if m = k then 1 else 0

theorem apply_eq (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (X : Fin 3 → ℝ) (a b : Fin 3) :
    φ X a b = ∑ m, X m * φ (ev m) a b := by
  rw [LinearMap.pi_apply_eq_sum_univ φ X]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem apply_eq' (M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (X : Fin 3 → ℝ) (k : Fin 3) :
    M X k = ∑ m, X m * M (ev m) k := by
  rw [LinearMap.pi_apply_eq_sum_univ M X]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- The root coordinate `(a, b)` on the plane, as a linear form in the coordinates `φ`. -/
def yv (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (a b : Fin 3) : V3 := fun m => φ (ev m) a b

theorem lf_yv (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (a b : Fin 3) (X : V3) : lf (yv φ a b) X = φ X a b := by
  rw [apply_eq]; simp only [lf, yv, Fin.sum_univ_three]; ring

/-! ### Restriction to the plane -/

/-- The root coordinate `(a, b)` restricted to the plane. -/
noncomputable def coord (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (ab : Fin 3 × Fin 3) :
    MvPolynomial (Fin 3) ℝ :=
  ∑ m, C (φ (ev m) ab.1 ab.2) * X m

/-- Restriction of a polynomial on `ℝ⁹` to the plane, in the coordinates `φ`. -/
noncomputable def restrict (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) :
    MvPolynomial (Fin 3 × Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  aeval (coord φ)

theorem eval_coord (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (ab : Fin 3 × Fin 3) (X : Fin 3 → ℝ) :
    eval X (coord φ ab) = φ X ab.1 ab.2 := by
  simp only [coord, map_sum, map_mul, eval_C, eval_X]
  rw [apply_eq]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- The restriction evaluates as the original polynomial at the point `φ X` of `ℝ⁹`. -/
theorem eval_restrict (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (p : MvPolynomial (Fin 3 × Fin 3) ℝ)
    (X : Fin 3 → ℝ) : eval X (restrict φ p) = eval (fun ab => φ X ab.1 ab.2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [restrict]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ab hp =>
    simp only [map_mul]
    rw [hp]
    congr 1
    simp only [restrict, aeval_X, eval_coord, eval_X]

theorem coord_hom (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (ab : Fin 3 × Fin 3) :
    (coord φ ab).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem rcA_hom (i j : Fin 3) : (rcA i j).IsHomogeneous 3 :=
  (IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_X_pow _ 3).sub
    (IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_X_pow _ 3)

theorem restrict_hom (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) {p : MvPolynomial (Fin 3 × Fin 3) ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) : (restrict φ p).IsHomogeneous n := by
  simpa [restrict] using hp.aeval (coord φ) (coord_hom φ)

/-- **Scheme-theoretic containment** of the plane curve `G = 0` in the cube variety: each
restricted row-minus-column cubic lies in the principal ideal `(G)`. -/
def Contained (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (G : MvPolynomial (Fin 3) ℝ) : Prop :=
  ∀ i j, restrict φ (rcA i j) ∈ Ideal.span {G}

/-! ### Change of basis of the plane -/

/-- The substitution `X ↦ M X` of plane coordinates. -/
noncomputable def subst (M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  aeval fun k => ∑ m, C (M (ev m) k) * X m

theorem eval_subst (M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (p : MvPolynomial (Fin 3) ℝ)
    (X : Fin 3 → ℝ) : eval X (subst M p) = eval (M X) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul]
    rw [hp]
    congr 1
    simp only [subst, aeval_X, map_sum, map_mul, eval_C, eval_X]
    rw [apply_eq']
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem subst_hom (M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) {G : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hG : G.IsHomogeneous d) : (subst M G).IsHomogeneous d := by
  simpa [subst] using
    hG.aeval _ fun k => IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_C_mul_X (M (ev m) k) m

/-- Restriction along `φ ∘ M` is restriction along `φ` followed by substitution of `M`. -/
theorem restrict_comp (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (p : MvPolynomial (Fin 3 × Fin 3) ℝ) : restrict (φ ∘ₗ M) p = subst M (restrict φ p) :=
  MvPolynomial.funext fun X => by rw [eval_restrict, eval_subst, eval_restrict]; rfl

theorem contained_comp {φ : (Fin 3 → ℝ) →ₗ[ℝ] R9} {G : MvPolynomial (Fin 3) ℝ}
    (hc : Contained φ G) (M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    Contained (φ ∘ₗ M) (subst M G) := by
  intro i j
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.mp (hc i j)
  rw [restrict_comp, hH, map_mul]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

theorem subst_symm (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (G : MvPolynomial (Fin 3) ℝ) :
    subst M.symm.toLinearMap (subst M.toLinearMap G) = G :=
  MvPolynomial.funext fun X => by
    rw [eval_subst, eval_subst]; simp

/-- **Basis independence.** The containment hypothesis for `(φ, G)` is equivalent to the one for
the changed basis `φ ∘ M` and the substituted equation. -/
theorem contained_comp_iff (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (G : MvPolynomial (Fin 3) ℝ)
    (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) :
    Contained (φ ∘ₗ M.toLinearMap) (subst M.toLinearMap G) ↔ Contained φ G := by
  refine ⟨fun h => ?_, fun h => contained_comp h _⟩
  have := contained_comp h M.symm.toLinearMap
  rwa [subst_symm, LinearMap.comp_assoc, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
    LinearEquiv.refl_toLinearMap, LinearMap.comp_id] at this

/-- The point `M⁻¹ P` of the new coordinates is the same point of `ℝ⁹` and lies on the
substituted curve exactly when `P` lies on `G`. -/
theorem point_comp (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (G : MvPolynomial (Fin 3) ℝ)
    (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (P : Fin 3 → ℝ) :
    (φ ∘ₗ M.toLinearMap) (M.symm P) = φ P ∧
      eval (M.symm P) (subst M.toLinearMap G) = eval P G := by
  refine ⟨by simp, by rw [eval_subst]; simp⟩

/-! ### A basis of a subspace -/

/-- The coordinates of the plane `W` given by a basis `b`. -/
noncomputable def frame {W : Submodule ℝ R9} (b : Module.Basis (Fin 3) ℝ W) :
    (Fin 3 → ℝ) →ₗ[ℝ] R9 :=
  W.subtype ∘ₗ b.equivFun.symm.toLinearMap

theorem frame_injective {W : Submodule ℝ R9} (b : Module.Basis (Fin 3) ℝ W) :
    Function.Injective (frame b) :=
  W.injective_subtype.comp b.equivFun.symm.injective

theorem frame_point {W : Submodule ℝ R9} (b : Module.Basis (Fin 3) ℝ W) (v : W) :
    frame b (b.equivFun v) = v := by
  simp [frame]

/-- Two bases of the same plane differ by the substitution of their transition map. -/
theorem frame_change {W : Submodule ℝ R9} (b b' : Module.Basis (Fin 3) ℝ W) :
    frame b' = frame b ∘ₗ (b'.equivFun.symm.trans b.equivFun).toLinearMap := by
  apply LinearMap.ext
  intro x
  simp [frame]

theorem contained_frame_change {W : Submodule ℝ R9} (b b' : Module.Basis (Fin 3) ℝ W)
    (G : MvPolynomial (Fin 3) ℝ) :
    Contained (frame b') (subst (b'.equivFun.symm.trans b.equivFun).toLinearMap G) ↔
      Contained (frame b) G := by
  rw [frame_change b b']
  exact contained_comp_iff _ _ _

/-! ### Degree reduction -/

/-- Homogeneous components of a product with a homogeneous factor of degree `m`. -/
theorem comp_mul {G H : MvPolynomial (Fin 3) ℝ} {m : ℕ} (hG : G.IsHomogeneous m) :
    (∀ k, homogeneousComponent (m + k) (G * H) = G * homogeneousComponent k H) ∧
      ∀ N < m, homogeneousComponent N (G * H) = 0 := by
  have expand : ∀ N, homogeneousComponent N (G * H) =
      ∑ i ∈ Finset.range (H.totalDegree + 1),
        if N = m + i then G * homogeneousComponent i H else 0 := by
    intro N
    conv_lhs => rw [← sum_homogeneousComponent H, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).mpr (hG.mul (homogeneousComponent_isHomogeneous i H)))
  refine ⟨fun k => ?_, fun N hN => ?_⟩
  · rw [expand]
    simp only [Nat.add_left_cancel_iff]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero, mul_zero]
      simp only [Finset.mem_range, not_lt] at hk
      omega
  · rw [expand]
    exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

theorem sum3_of_hom {G : MvPolynomial (Fin 3) ℝ} {n : ℕ} (hG : G.IsHomogeneous n)
    {d : Fin 3 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 + d 2 = n := by
  have h := hG.degree_eq_sum_deg_support hd
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
  omega

/-- A homogeneous polynomial of degree one evaluates as a linear form. -/
theorem eval_deg1 {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous 1) :
    ∃ ℓ : V3, ∀ X : Fin 3 → ℝ, eval X H = lf ℓ X := by
  refine ⟨fun k => ∑ d ∈ H.support, coeff d H * (d k : ℝ), fun X => ?_⟩
  rw [eval_eq']
  simp only [lf, Fin.prod_univ_three, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hs := sum3_of_hom hH hd
  obtain ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ :
      (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
        (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) := by omega
  all_goals simp only [h0, h1, h2, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one]; ring

/-- Entry `(i, j)` of the symmetric matrix of a monomial of degree two. -/
noncomputable def Em (d : Fin 3 →₀ ℕ) (i j : Fin 3) : ℝ :=
  if i = j then (d i : ℝ) * ((d i : ℝ) - 1) / 2 else (d i : ℝ) * (d j : ℝ) / 2

theorem Em_symm (d : Fin 3 →₀ ℕ) (i j : Fin 3) : Em d i j = Em d j i := by
  unfold Em
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

theorem Qq_eq (A : Fin 3 → V3) (X : V3) : Qq A X = ∑ i, ∑ j, A i j * X i * X j := by
  simp only [Qq, Bq, Mv, lf, vec0, vec1, vec2, Fin.sum_univ_three]; ring

/-- A homogeneous polynomial of degree two evaluates as a quadratic form `Xᵀ A X`, `A`
symmetric. -/
theorem eval_deg2 {G : MvPolynomial (Fin 3) ℝ} (hG : G.IsHomogeneous 2) :
    ∃ A : Fin 3 → V3, (∀ i j, A i j = A j i) ∧ ∀ X : Fin 3 → ℝ, eval X G = Qq A X := by
  refine ⟨fun i j => ∑ d ∈ G.support, coeff d G * Em d i j,
    fun i j => Finset.sum_congr rfl fun d _ => by rw [Em_symm], fun X => ?_⟩
  rw [Qq_eq, eval_eq']
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hs := sum3_of_hom hG hd
  have b0 : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
  have b1 : d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 := by omega
  have b2 : d 2 = 0 ∨ d 2 = 1 ∨ d 2 = 2 := by omega
  rcases b0 with h0 | h0 | h0 <;> rcases b1 with h1 | h1 | h1 <;> rcases b2 with h2 | h2 | h2 <;>
    (try omega) <;> simp [Em, h0, h1, h2] <;> ring

/-! ### The embedding -/

/-- An injective basis of the plane makes three root forms independent. -/
theorem emb_of_injective (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (hφ : Function.Injective φ) :
    ∃ i j k l m o, det3 (yv φ i j) (yv φ k l) (yv φ m o) ≠ 0 := by
  by_contra hd
  simp only [not_exists, not_not] at hd
  -- a nonzero vector annihilated by all nine root forms
  suffices h : ∃ X : V3, X ≠ 0 ∧ ∀ i j, lf (yv φ i j) X = 0 by
    obtain ⟨X, hX, hz⟩ := h
    apply hX
    apply hφ
    rw [map_zero]
    funext i j
    rw [← lf_yv]
    exact hz i j
  by_cases hall : ∀ i j, yv φ i j = 0
  · refine ⟨ev 0, fun h => ?_, fun i j => by rw [hall i j, lf_zero_left]⟩
    have := congrFun h 0
    simp [ev] at this
  simp only [not_forall] at hall
  obtain ⟨a, b, hu⟩ := hall
  set u := yv φ a b
  by_cases hpar : ∀ i j, cross u (yv φ i j) = 0
  · have hz : ∀ w : V3, ∀ i j, lf (yv φ i j) (cross u w) = 0 := by
      intro w i j
      rw [lf_cross, det3_swap12, det3_eq_zero_of_cross (hpar i j), neg_zero]
    by_cases h0 : cross u (ev 0) = 0
    · refine ⟨cross u (ev 1), fun h1 => hu ?_, hz _⟩
      have a1 := congrFun h0 1
      have a2 := congrFun h0 2
      have b0 := congrFun h1 2
      simp [cross, ev] at a1 a2 b0
      apply v3_ext <;> simp [*]
    · exact ⟨cross u (ev 0), h0, hz _⟩
  · simp only [not_forall] at hpar
    obtain ⟨c, e, hce⟩ := hpar
    refine ⟨cross u (yv φ c e), hce, fun i j => ?_⟩
    rw [lf_cross]
    exact hd i j a b c e

/-! ### The exclusion -/

/-- **No plane curve through a positive distinct grid.** Let `φ` be a basis of a plane of `ℝ⁹`,
`G` a homogeneous polynomial in its coordinates, of any degree, with the restricted
row-minus-column cubics in the ideal `(G)`, and `P` a point with `G(P) = 0`. Then the root
coordinates of `φ P` are not all positive and pairwise distinct. -/
theorem no_plane_curve (φ : (Fin 3 → ℝ) →ₗ[ℝ] R9) (hφ : Function.Injective φ)
    (G : MvPolynomial (Fin 3) ℝ) {d : ℕ} (hG : G.IsHomogeneous d) (hc : Contained φ G)
    (P : Fin 3 → ℝ) (hP : eval P G = 0) (hpos : ∀ i j, 0 < φ P i j)
    (hinj : Function.Injective2 (φ P)) : False := by
  have hemb := emb_of_injective φ hφ
  have hposy : ∀ i j, 0 < lf (yv φ i j) P := fun i j => by rw [lf_yv]; exact hpos i j
  have hinjy : Function.Injective2 fun i j => lf (yv φ i j) P := by
    simp only [lf_yv]; exact hinj
  have hrc : ∀ i j X, eval X (restrict φ (rcA i j)) =
      ∑ k, lf (yv φ i k) X ^ 3 - ∑ k, lf (yv φ k j) X ^ 3 := by
    intro i j X
    simp [eval_restrict, rcA, lf_yv]
  choose H hH using fun i j => Ideal.mem_span_singleton.mp (hc i j)
  have hhom : ∀ i j, (restrict φ (rcA i j)).IsHomogeneous 3 := fun i j =>
    restrict_hom φ (rcA_hom i j)
  -- degree `≥ 3` and the zero equation: scalar multiples of `G`
  have cubic : (∀ i j, ∃ c : ℝ, ∀ X, eval X (restrict φ (rcA i j)) = c * eval X G) → False :=
    fun h => PlaneCubic.no_plane_cubic_of_mem (yv φ) hemb (fun X => eval X G)
      (fun i j => by
        obtain ⟨c, hc'⟩ := h i j
        exact ⟨c, fun X => by rw [← hrc, hc']⟩) P hP hposy hinjy
  by_cases hG0 : G = 0
  · exact cubic fun i j => ⟨0, fun X => by rw [hH i j, hG0]; simp⟩
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | rfl | hd
  · -- degree `0`: a constant vanishing at `P`
    apply hG0
    have e := homogeneousComponent_eq_self hG
    rw [homogeneousComponent_zero] at e
    rw [← e] at hP ⊢
    rw [eval_C] at hP
    rw [hP, C_0]
  · -- degree `1`: the line `G = 0` through `P`
    obtain ⟨g, hg⟩ := eval_deg1 hG
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hG0 (MvPolynomial.funext fun X => by rw [hg, lf_zero_left, map_zero])
    have hP0 : P ≠ 0 := ne_zero_of_pos hposy
    have hgP : lf g P = 0 := by rw [← hg]; exact hP
    set n := cross g P
    have hgn : lf g n = 0 := by rw [lf_cross, det3_self12]
    have hcn : cross n P ≠ 0 := by
      intro h
      have e : cross n P = lf g P • P - lf P P • g := PlaneCubic.cross_cross g P P
      rw [h, hgP, zero_smul, zero_sub, eq_comm, neg_eq_zero] at e
      rcases smul_eq_zero.mp e with h' | h'
      · exact (lf_self_pos hP0).ne' h'
      · exact hg0 h'
    have hline : ∀ j : Fin 3, ∀ l t : ℝ, ∑ k, lf (yv φ 0 k) (l • P + t • n) ^ 3 =
        ∑ k, lf (yv φ k j) (l • P + t • n) ^ 3 := by
      intro j l t
      have e := hrc 0 j (l • P + t • n)
      rw [hH, map_mul, hg, lf_add, lf_smul, lf_smul, hgP, hgn] at e
      linarith
    have hM : ∀ j : Fin 3, ∑ k, lf (yv φ 0 k) P ^ 3 = ∑ k, lf (yv φ k j) P ^ 3 ∧
        ∑ k, lf (yv φ 0 k) P ^ 2 * lf (yv φ 0 k) n =
          ∑ k, lf (yv φ k j) P ^ 2 * lf (yv φ k j) n ∧
        ∑ k, lf (yv φ 0 k) P * lf (yv φ 0 k) n ^ 2 =
          ∑ k, lf (yv φ k j) P * lf (yv φ k j) n ^ 2 ∧
        ∑ k, lf (yv φ 0 k) n ^ 3 = ∑ k, lf (yv φ k j) n ^ 3 := fun j =>
      moments_of_line (fun k => lf (yv φ 0 k) P) (fun k => lf (yv φ 0 k) n)
        (fun k => lf (yv φ k j) P) (fun k => lf (yv φ k j) n) fun l t => by
          have := hline j l t
          simp only [lf_add, lf_smul] at this
          exact this
    obtain ⟨κ, hκ⟩ := line_core (fun i j => lf (yv φ i j) P) (fun i j => (lf (yv φ i j) n : ℂ))
      hposy hinjy (fun j => (hM j).1) (fun j => by exact_mod_cast (hM j).2.1)
      (fun j => by exact_mod_cast (hM j).2.2.1) (fun j => by exact_mod_cast (hM j).2.2.2)
    obtain ⟨i, j, k, l, m, o, hdet⟩ := hemb
    have hframe : det3 n (cross n P) P ≠ 0 := by
      rw [det3_cross_mid]; exact neg_ne_zero.mpr (lf_self_pos hcn).ne'
    have e : ∀ i j, (1 : ℂ) * (lf (yv φ i j) n : ℂ) + 0 * (lf (yv φ i j) (cross n P) : ℂ) =
        κ * (lf (yv φ i j) P : ℂ) := fun i j => by rw [one_mul, zero_mul, add_zero]; exact hκ i j
    exact one_ne_zero (cramer_ab (frame_det_ne hframe hdet) (e i j) (e k l) (e m o)).1
  · -- degree `2`: a quadric times linear forms
    obtain ⟨A, hsym, hA⟩ := eval_deg2 hG
    refine no_plane_quadric A hsym (yv φ) hemb (fun i j => ?_) P (by rw [← hA]; exact hP)
      hposy hinjy
    have e : restrict φ (rcA i j) = G * homogeneousComponent 1 (H i j) := by
      rw [← (comp_mul hG).1 1, ← hH, homogeneousComponent_eq_self (hhom i j)]
    obtain ⟨ℓ, hℓ⟩ := eval_deg1 (homogeneousComponent_isHomogeneous 1 (H i j))
    exact ⟨ℓ, fun X => by rw [← hrc, e, map_mul, hA, hℓ]⟩
  · -- degree `≥ 3`
    refine cubic fun i j => ?_
    rcases Nat.eq_or_lt_of_le hd with h3 | h4
    · subst h3
      refine ⟨coeff 0 (H i j), fun X => ?_⟩
      have e : restrict φ (rcA i j) = G * C (coeff 0 (H i j)) := by
        rw [← homogeneousComponent_zero, ← (comp_mul hG).1 0, ← hH,
          homogeneousComponent_eq_self (hhom i j)]
      rw [e, map_mul, eval_C, mul_comm]
    · refine ⟨0, fun X => ?_⟩
      have e : restrict φ (rcA i j) = 0 := by
        rw [← homogeneousComponent_eq_self (hhom i j), hH, (comp_mul hG).2 3 h4]
      rw [e, map_zero, zero_mul]

/-- **Subspace form.** For a 3-dimensional subspace `W` of `ℝ⁹` with any basis `b`, a homogeneous
equation `G` in the coordinates of `b` whose ideal contains the restricted row-minus-column cubics
does not vanish at any `v ∈ W` with positive, pairwise distinct root coordinates. By
`contained_frame_change` the hypothesis does not depend on the basis. -/
theorem no_plane_curve_subspace (W : Submodule ℝ R9) (b : Module.Basis (Fin 3) ℝ W)
    (G : MvPolynomial (Fin 3) ℝ) {d : ℕ} (hG : G.IsHomogeneous d) (hc : Contained (frame b) G)
    (v : W) (hv : eval (b.equivFun v) G = 0) (hpos : ∀ i j, 0 < (v : R9) i j)
    (hinj : Function.Injective2 (v : R9)) : False :=
  no_plane_curve (frame b) (frame_injective b) G hG hc (b.equivFun v) hv
    (by rw [frame_point]; exact hpos) (by rw [frame_point]; exact hinj)

end OMA.SemiMagicCubes.PlaneEquation

#print axioms OMA.SemiMagicCubes.PlaneEquation.eval_restrict
#print axioms OMA.SemiMagicCubes.PlaneEquation.restrict_comp
#print axioms OMA.SemiMagicCubes.PlaneEquation.contained_comp_iff
#print axioms OMA.SemiMagicCubes.PlaneEquation.point_comp
#print axioms OMA.SemiMagicCubes.PlaneEquation.frame_change
#print axioms OMA.SemiMagicCubes.PlaneEquation.contained_frame_change
#print axioms OMA.SemiMagicCubes.PlaneEquation.comp_mul
#print axioms OMA.SemiMagicCubes.PlaneEquation.eval_deg1
#print axioms OMA.SemiMagicCubes.PlaneEquation.eval_deg2
#print axioms OMA.SemiMagicCubes.PlaneEquation.emb_of_injective
#print axioms OMA.SemiMagicCubes.PlaneEquation.no_plane_curve
#print axioms OMA.SemiMagicCubes.PlaneEquation.no_plane_curve_subspace
