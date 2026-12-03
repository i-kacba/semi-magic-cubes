import WholeSquareShiftFinitenessBridge
import WholeSquareSpectralCorrespondence
import WholeSquareMixedCubicBandRatios

/-! The two charts of the spectral sextic and its common Faltings input with
the shift curves. The accompanying proof gives the projective construction
and the geometric interpretation of the branch data. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralFinitenessBridge

open WholeSquareSpectralNorm (specAbscissae SpectralFiniteness branchCard hyperelliptic_form)
open WholeSquareShiftFinitenessBridge (points no_multiple_root SmoothSexticFiniteness shift_finiteness)

section Charts

variable {K : Type*} [Field K]

/-- The two affine charts over the standard cover of the base projective line. -/
def Affine (A B x y : K) : Prop := y^2 = x^6+A*x^3+B

def AtInfinity (A B u v : K) : Prop := v^2 = 1+A*u^3+B*u^6

theorem overlap {A B x y : K} (hx : x ≠ 0) :
    AtInfinity A B x⁻¹ (y/x^3) ↔ Affine A B x y := by
  unfold AtInfinity Affine
  constructor <;> intro h
  · field_simp [hx] at h
    linear_combination h
  · field_simp [hx]
    linear_combination h

theorem overlap_inverse {x y : K} (hx : x ≠ 0) :
    (x⁻¹⁻¹, (y/x^3)/(x⁻¹)^3) = (x,y) := by
  simp only [inv_inv, Prod.mk.injEq, true_and]
  field_simp [hx]

theorem infinity_fibre {A B v : K} :
    AtInfinity A B 0 v ↔ v = 1 ∨ v = -1 := by
  unfold AtInfinity
  simp [show v^2 = 1 ↔ v = 1 ∨ v = -1 by
    simpa only [one_pow] using (sq_eq_sq_iff_eq_or_eq_neg (a := v) (b := (1:K)))]

end Charts

/-- Smoothness in both charts, in the form of the hypersurface Jacobian test
over the algebraic closure. -/
theorem chart_jacobians {A B : ℂ} (constant : B ≠ 0) (disc : A^2 ≠ 4*B) :
    (∀ x y, Affine A B x y → 2*y ≠ 0 ∨ 6*x^5+3*A*x^2 ≠ 0) ∧
    (∀ u v, AtInfinity A B u v → 2*v ≠ 0 ∨ 3*A*u^2+6*B*u^5 ≠ 0) := by
  have jac {y : ℂ} (hy : y ≠ 0) : 2*y ≠ 0 := mul_ne_zero (by norm_num) hy
  constructor
  · intro x y h
    by_cases hy : y = 0
    · right
      apply no_multiple_root constant disc
      simpa [Affine,hy] using h.symm
    · exact Or.inl (jac hy)
  · intro u v h
    by_cases hv : v = 0
    · right
      intro hd
      have f : 1+A*u^3+B*u^6 = 0 := by simpa [AtInfinity,hv] using h.symm
      have hu : u ≠ 0 := by
        rintro rfl
        norm_num at f
      have e : (3*u^2)*(A+2*B*u^3) = 0 := by linear_combination hd
      have lin := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu))
      apply disc
      linear_combination (A+2*B*u^3)*lin - 4*B*f
    · exact Or.inl (jac hv)

section Spectral

open Polynomial

noncomputable def spectralPolynomial (R : ℂ) : Polynomial ℂ := (X^3-C 1)*(X^3-C (1+R))

/-- The six affine branch values are distinct. The algebraic multiplicities
are recorded by `roots`, so no point at infinity contributes to this count. -/
theorem spectral_branches {R : ℂ} (h0 : R ≠ 0) (h1 : R ≠ -1) :
    (spectralPolynomial R).roots.card = 6 ∧ (spectralPolynomial R).roots.Nodup := by
  have hB : 1+R ≠ 0 := by
    intro e
    apply h1
    linear_combination e
  have hc : (1:ℂ) ≠ 1+R := by
    intro e
    apply h0
    linear_combination -e
  obtain ⟨_,card,nd⟩ := WholeSquareMixedCubicBand.sextic_branch_data one_ne_zero hB hc
    (one_ne_zero : (1:ℂ) ≠ 0)
  simpa [spectralPolynomial] using And.intro card nd

theorem spectral_coefficients {K : Type*} [CommRing K] (R x : K) :
    (1-x^3)*(1+R-x^3) = x^6+(-(2+R))*x^3+(1+R) := by ring

private theorem denominator_ne_zero {x : ℚ} (hx : x ≠ 1) : 1-x^3 ≠ 0 :=
  sub_ne_zero.mpr (fun e => hx (by
    simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective e.symm))

/-- The exact inverse of the spectral substitution on the source open set. -/
theorem ordinate_iff {R x z : ℚ} (hx : x ≠ 1) :
    Affine (-(2+R)) (1+R) x ((1-x^3)*z) ↔ (1-x^3)*(z^2-1) = R := by
  constructor
  · intro h
    change ((1-x^3)*z)^2 = x^6+(-(2+R))*x^3+(1+R) at h
    apply mul_left_cancel₀ (denominator_ne_zero hx)
    linear_combination h
  · intro h
    have e := hyperelliptic_form h
    rw [spectral_coefficients] at e
    exact e

theorem specAbscissae_iff_norm {R x : ℚ} :
    x ∈ specAbscissae R ↔ 0<x ∧ x≠1 ∧ ∃ z : ℚ, (1-x^3)*(z^2-1)=R := by
  constructor
  · rintro ⟨xp,hx,y,hy⟩
    refine ⟨xp,hx,y/(1-x^3),(ordinate_iff hx).1 ?_⟩
    unfold Affine
    have e : (1-x^3)*(y/(1-x^3))=y := by field_simp [denominator_ne_zero hx]
    rwa [e, ← spectral_coefficients]
  · rintro ⟨xp,hx,z,hz⟩
    exact ⟨xp,hx,(1-x^3)*z,hyperelliptic_form hz⟩

/-- The point above `x = 1` is excluded by the original denominator. -/
theorem affine_branch_one {R y : ℚ} :
    Affine (-(2+R)) (1+R) 1 y ↔ y = 0 := by
  unfold Affine
  rw [← spectral_coefficients]
  simp

theorem specAbscissae_eq (R : ℚ) :
    specAbscissae R = (Prod.fst '' points (-(2+R)) (1+R)) ∩ {x | 0<x ∧ x≠1} := by
  ext x
  constructor
  · rintro ⟨xp,hx,y,hy⟩
    refine ⟨⟨(x,y),?_,rfl⟩,xp,hx⟩
    rw [spectral_coefficients] at hy
    exact hy
  · rintro ⟨⟨⟨w,y⟩,hy,rfl⟩,hp,hx⟩
    refine ⟨hp,hx,y,?_⟩
    rw [spectral_coefficients]
    exact hy

theorem spectral_chart_smooth {R : ℂ} (h0 : R ≠ 0) (h1 : R ≠ -1) :
    (∀ x y, Affine (-(2+R)) (1+R) x y → 2*y ≠ 0 ∨ 6*x^5+3*(-(2+R))*x^2 ≠ 0) ∧
    (∀ u v, AtInfinity (-(2+R)) (1+R) u v → 2*v ≠ 0 ∨
      3*(-(2+R))*u^2+6*(1+R)*u^5 ≠ 0) := by
  have c : 1+R ≠ 0 := by
    intro h
    apply h1
    linear_combination h
  have d : (-(2+R))^2 ≠ 4*(1+R) := by
    intro h
    apply pow_ne_zero 2 h0
    linear_combination h
  exact chart_jacobians c d

/-- At the nonzero exceptional parameter, cancel the square factor to
obtain the quartic chart away from the singular point `(0,0)`. -/
theorem minus_one_quartic {x y : ℚ} (hx : x ≠ 0) :
    Affine (-1) 0 x y ↔ (y/x)^2 = x*(x^3-1) := by
  unfold Affine
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hx)]
  ring_nf

/-- At the zero parameter the affine model splits into two graphs. -/
theorem zero_parameter {x y : ℚ} :
    Affine (-2) 1 x y ↔ y = x^3-1 ∨ y = -(x^3-1) := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  unfold Affine
  ring_nf

theorem spectral_finiteness (f : SmoothSexticFiniteness) : SpectralFiniteness := by
  intro R h0 h1
  let A : ℚ := -(2+R)
  let B : ℚ := 1+R
  have c : (B:ℂ) ≠ 0 := by
    have : B ≠ 0 := by
      intro h
      apply h1
      change 1+R=0 at h
      linear_combination h
    exact_mod_cast this
  have d : (A:ℂ)^2 ≠ 4*(B:ℂ) := by
    have : A^2 ≠ 4*B := by
      intro h
      apply pow_ne_zero 2 h0
      dsimp [A,B] at h
      linear_combination h
    exact_mod_cast this
  rw [specAbscissae_eq]
  exact ((f A B (no_multiple_root c d)).image Prod.fst).subset Set.inter_subset_left

end Spectral

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCanonicalFibres (FibreFinite)

/-- The same smooth-sextic finiteness input covers the spectral and shift
steps of the existing menu argument. Rectangle fibres use a cubic cover. -/
theorem finite_from_norm_menu (f : SmoothSexticFiniteness) (RF : FibreFinite)
    {T : Set ℚ} (ft : T.Finite) (nondeg : ∀ R ∈ T, R≠0 ∧ R≠-1) :
    {g ∈ candidates | ∃ R ∈ T, ∃ i j p q : Fin 3, (i,j)≠(p,q) ∧
      branchCard R g i j ∧ branchCard R g p q}.Finite :=
  WholeSquareSpectralNorm.finite_from_norm_menu (spectral_finiteness f) RF (shift_finiteness f) ft nondeg

open WholeSquareSpectralDenominator (first second)

theorem finite_small_denominator (f : SmoothSexticFiniteness) (RF : FibreFinite) (B : ℕ) :
    {g ∈ candidates | min (first g).den (second g).den ≤ B}.Finite :=
  WholeSquareSpectralDenominator.finite_small_denominator (spectral_finiteness f) RF (shift_finiteness f) B

open WholeSquareSpectralCorrespondence (Supported UnitEquationFinite)

theorem finite_iff_common_support (f : SmoothSexticFiniteness) (RF : FibreFinite)
    (unit : UnitEquationFinite) :
    candidates.Finite ↔ ∃ S : Finset ℕ, ∀ g ∈ candidates,
      Supported S (first g) ∨ Supported S (second g) :=
  WholeSquareSpectralCorrespondence.finite_iff_common_support (spectral_finiteness f) RF (shift_finiteness f) unit

#print axioms overlap
#print axioms overlap_inverse
#print axioms infinity_fibre
#print axioms chart_jacobians
#print axioms spectral_branches
#print axioms spectral_coefficients
#print axioms ordinate_iff
#print axioms specAbscissae_iff_norm
#print axioms affine_branch_one
#print axioms specAbscissae_eq
#print axioms spectral_chart_smooth
#print axioms minus_one_quartic
#print axioms zero_parameter
#print axioms spectral_finiteness
#print axioms finite_from_norm_menu
#print axioms finite_small_denominator
#print axioms finite_iff_common_support

end OMA.SemiMagicCubes.WholeSquareSpectralFinitenessBridge
