import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Abel

/-! Coordinate rings of the two degree-two charts of a monic sextic.
The overlap is computed over the Laurent base after substituting `u = x⁻¹`. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralSexticAtlas

noncomputable section

open Polynomial LaurentPolynomial

section Quadratic

variable {R : Type*} [CommRing R]

def equation (f : R) : Polynomial R := X^2 - Polynomial.C f

theorem equation_monic (f : R) : (equation f).Monic := monic_X_pow_sub_C f (by decide)

noncomputable def chartBasis [Nontrivial R] (f : R) :
    Module.Basis (Fin 2) R (AdjoinRoot (equation f)) := by
  have h : (equation f).natDegree = 2 := natDegree_X_pow_sub_C
  exact (AdjoinRoot.powerBasis' (equation_monic f)).basis.reindex (finCongr h)

private theorem eval_equation {S : Type*} [CommRing S] (f : R) (i : R →+* S) (z : S) :
    (equation f).eval₂ i z = z^2 - i f := by
  simp only [equation, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C]

theorem root_sq (f : R) :
    AdjoinRoot.root (equation f)^2 = AdjoinRoot.of (equation f) f := by
  apply sub_eq_zero.mp
  rw [← eval_equation]
  exact AdjoinRoot.eval₂_root (equation f)

private def rescale (f t : R) :
    AdjoinRoot (equation (t^2*f)) →ₐ[R] AdjoinRoot (equation f) :=
  AdjoinRoot.liftAlgHom (equation (t^2*f)) (Algebra.ofId _ _)
    (AdjoinRoot.of (equation f) t * AdjoinRoot.root (equation f)) (by
      change (equation (t^2*f)).eval₂ (AdjoinRoot.of (equation f)) _ = 0
      rw [eval_equation, mul_pow, root_sq, map_mul, map_pow, sub_self])

private def unscale (f : R) (t : Rˣ) :
    AdjoinRoot (equation f) →ₐ[R] AdjoinRoot (equation ((t:R)^2*f)) :=
  AdjoinRoot.liftAlgHom (equation f) (Algebra.ofId _ _)
    (AdjoinRoot.of (equation ((t:R)^2*f)) (↑(t⁻¹) : R) * AdjoinRoot.root _) (by
      change (equation f).eval₂ (AdjoinRoot.of (equation ((t:R)^2*f))) _ = 0
      rw [eval_equation, mul_pow, root_sq, ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, Units.inv_mul,
        one_pow, one_mul, sub_self])

/-- Rescaling the ordinate by a unit identifies the two quadratic algebras. -/
def rescaleEquiv (f : R) (t : Rˣ) :
    AdjoinRoot (equation ((t:R)^2*f)) ≃ₐ[R] AdjoinRoot (equation f) := by
  refine AlgEquiv.ofAlgHom (rescale f t) (unscale f t) ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change (rescale f t) ((unscale f t) (AdjoinRoot.root _)) = AdjoinRoot.root _
    simp only [unscale, rescale, AdjoinRoot.liftAlgHom_root, map_mul, AdjoinRoot.liftAlgHom_of,
      Algebra.ofId_apply, AdjoinRoot.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · apply AdjoinRoot.algHom_ext
    change (unscale f t) ((rescale f t) (AdjoinRoot.root _)) = AdjoinRoot.root _
    simp only [unscale, rescale, AdjoinRoot.liftAlgHom_root, map_mul, AdjoinRoot.liftAlgHom_of,
      Algebra.ofId_apply, AdjoinRoot.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem rescaleEquiv_root (f : R) (t : Rˣ) :
    rescaleEquiv f t (AdjoinRoot.root _) = AdjoinRoot.of (equation f) (t:R) * AdjoinRoot.root _ := by
  simp [rescaleEquiv, rescale]

end Quadratic

section Sextic

variable {K : Type*} [CommRing K]

def forwardRhs (A B : K) : Polynomial K := X^6 + Polynomial.C A * X^3 + Polynomial.C B

def reverseRhs (A B : K) : Polynomial K := 1 + Polynomial.C A * X^3 + Polynomial.C B * X^6

theorem reverse_laurent (A B : K) :
    invert (toLaurent (reverseRhs A B)) = T (-3)^2 * toLaurent (forwardRhs A B) := by
  calc
    _ = 1 + LaurentPolynomial.C A * T (-3) + LaurentPolynomial.C B * T (-6) := by
      simp only [reverseRhs, map_add, map_one, map_mul, toLaurent_C, toLaurent_X_pow,
        invert_C, invert_T]
      rfl
    _ = _ := by
      simp only [forwardRhs, map_add, toLaurent_X_pow, toLaurent_C_mul_X_pow, toLaurent_C]
      rw [T_pow]
      change _ = (T (-6):K[T;T⁻¹]) * (T 6 + LaurentPolynomial.C A * T 3 + LaurentPolynomial.C B)
      rw [mul_add, mul_add, ← T_add, mul_left_comm (T (-6)) (LaurentPolynomial.C A),
        ← T_add, mul_comm (T (-6)) (LaurentPolynomial.C B)]
      rfl

/-- The actual overlap algebra isomorphism, over `K[x,x⁻¹]`. The source has
already been re-expressed in the `x` base using `LaurentPolynomial.invert`. -/
noncomputable def overlapAlgebra (A B : K) :
    AdjoinRoot (equation (invert (toLaurent (reverseRhs A B)))) ≃ₐ[K[T;T⁻¹]]
      AdjoinRoot (equation (toLaurent (forwardRhs A B))) := by
  rw [reverse_laurent]
  exact rescaleEquiv _ (unitOfInvertible (T (-3) : K[T;T⁻¹]))

/-- The constant summand of each overlap section is a Čech coboundary. -/
theorem cech_constant_coboundary (f : K[T;T⁻¹]) :
    ∃ p q : K[X], f = p.toLaurent + invert q.toLaurent := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p,q,ef⟩ := hf
    obtain ⟨r,s,eg⟩ := hg
    refine ⟨p+r,q+s,?_⟩
    rw [ef,eg]
    simp only [map_add]
    abel
  | C_mul_T n a =>
    by_cases hn : 0 ≤ n
    · exact ⟨monomial n.toNat a,0,by simp [Int.toNat_of_nonneg hn]⟩
    let k : ℕ := (-n).toNat
    have hk : (k:ℤ) = -n := Int.toNat_of_nonneg (by omega)
    exact ⟨0,monomial k a,by simp [hk]⟩

private def oddChartRestriction (q : K[X]) : K[T;T⁻¹] := invert q.toLaurent * T (-3)

private theorem odd_restriction_monomial (n : ℕ) (a : K) :
    oddChartRestriction (monomial n a) = LaurentPolynomial.C a * T (-(n:ℤ)-3) := by
  simp only [oddChartRestriction, toLaurent_C_mul_T, map_mul, invert_C, invert_T,
    mul_T_assoc, sub_eq_add_neg]

private theorem odd_normal_form (f : K[T;T⁻¹]) :
    ∃ (p q : K[X]) (a b : K), f = p.toLaurent + oddChartRestriction q +
      LaurentPolynomial.C a * T (-1) + LaurentPolynomial.C b * T (-2) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p,q,a,b,ef⟩ := hf
    obtain ⟨r,s,c,d,eg⟩ := hg
    refine ⟨p+r,q+s,a+c,b+d,?_⟩
    rw [ef,eg]
    simp only [oddChartRestriction, map_add, add_mul]
    abel
  | C_mul_T n a =>
    by_cases hn : 0 ≤ n
    · refine ⟨monomial n.toNat a,0,0,0,?_⟩
      simp [oddChartRestriction, Int.toNat_of_nonneg hn]
    by_cases h₁ : n = -1
    · subst n
      exact ⟨0,0,a,0,by simp [oddChartRestriction]⟩
    by_cases h₂ : n = -2
    · subst n
      exact ⟨0,0,0,a,by simp [oddChartRestriction]⟩
    let k : ℕ := (-3-n).toNat
    have hk : (k:ℤ) = -3-n := Int.toNat_of_nonneg (by omega)
    refine ⟨0,monomial k a,0,0,?_⟩
    simp [odd_restriction_monomial, hk]

private theorem coeff_monomial (a : K) (n j : ℤ) :
    (LaurentPolynomial.C a * T n).coeff j = if n=j then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem chart_coeffs (p : K[X]) {j : ℤ} (hj : j = -1 ∨ j = -2) :
    p.toLaurent.coeff j = 0 ∧ (oddChartRestriction p).coeff j = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [oddChartRestriction, map_add, add_mul] at hp hq ⊢
    simp [-coeff_toLaurent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp.1, hp.2, hq.1, hq.2]
  | monomial n a =>
    have h₁ : (n:ℤ) ≠ j := by omega
    have h₂ : -(n:ℤ)-3 ≠ j := by omega
    simp [toLaurent_C_mul_T, odd_restriction_monomial, coeff_monomial, h₁, h₂]

/-- The nonconstant summand of the two-chart Čech calculation has exactly
two residual coefficients, those of `x⁻¹y` and `x⁻²y`. -/
theorem cech_coordinates (f : K[T;T⁻¹]) :
    ∃ p q : K[X], f = p.toLaurent + invert q.toLaurent * T (-3) +
      LaurentPolynomial.C (f.coeff (-1)) * T (-1) +
      LaurentPolynomial.C (f.coeff (-2)) * T (-2) := by
  obtain ⟨p,q,a,b,h⟩ := odd_normal_form f
  have first : f.coeff (-1) = a := by
    rw [h]
    simp [-coeff_toLaurent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      (chart_coeffs p (j:=-1) (Or.inl rfl)).1, (chart_coeffs q (j:=-1) (Or.inl rfl)).2]
  have second : f.coeff (-2) = b := by
    rw [h]
    simp [-coeff_toLaurent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      (chart_coeffs p (j:=-2) (Or.inr rfl)).1, (chart_coeffs q (j:=-2) (Or.inr rfl)).2]
  exact ⟨p,q,by simpa only [first,second,oddChartRestriction] using h⟩

/-- The two residual coefficients vanish exactly on the sum of the chart images. -/
theorem cech_coboundary_iff (f : K[T;T⁻¹]) :
    (∃ p q : K[X], f = p.toLaurent + invert q.toLaurent * T (-3)) ↔
      f.coeff (-1) = 0 ∧ f.coeff (-2) = 0 := by
  constructor
  · rintro ⟨p,q,rfl⟩
    change (p.toLaurent + oddChartRestriction q).coeff (-1) = 0 ∧
      (p.toLaurent + oddChartRestriction q).coeff (-2) = 0
    simp [-coeff_toLaurent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      (chart_coeffs p (j:=-1) (Or.inl rfl)).1, (chart_coeffs q (j:=-1) (Or.inl rfl)).2,
      (chart_coeffs p (j:=-2) (Or.inr rfl)).1, (chart_coeffs q (j:=-2) (Or.inr rfl)).2]
  · rintro ⟨ha,hb⟩
    obtain ⟨p,q,h⟩ := cech_coordinates f
    exact ⟨p,q,by simpa only [ha,hb,map_zero,zero_mul,add_zero] using h⟩

def cechCoefficients : K[T;T⁻¹] →ₗ[K] K × K where
  toFun f := (f.coeff (-1),f.coeff (-2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cech_coefficients_surjective :
    Function.Surjective (cechCoefficients (K:=K)) := by
  rintro ⟨a,b⟩
  let f : K[T;T⁻¹] := LaurentPolynomial.C a * T (-1) + LaurentPolynomial.C b * T (-2)
  refine ⟨f,?_⟩
  change (f.coeff (-1), f.coeff (-2)) = (a,b)
  simp [f, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]

/-- The submodule defining the quotient consists exactly of two-chart coboundaries. -/
theorem cech_mem_ker (f : K[T;T⁻¹]) :
    f ∈ LinearMap.ker (cechCoefficients (K:=K)) ↔
      ∃ p q : K[X], f = p.toLaurent + invert q.toLaurent * T (-3) := by
  rw [cech_coboundary_iff, LinearMap.mem_ker]
  change (f.coeff (-1), f.coeff (-2)) = (0,0) ↔ _
  simp only [Prod.mk.injEq]

def cechQuotientEquiv : (K[T;T⁻¹] ⧸ LinearMap.ker (cechCoefficients (K:=K))) ≃ₗ[K] K × K :=
  LinearMap.quotKerEquivOfSurjective _ cech_coefficients_surjective

end Sextic

/-- The quotient in the nonconstant summand has dimension two over the base field. -/
theorem cech_finrank (K : Type*) [Field K] :
    Module.finrank K (K[T;T⁻¹] ⧸ LinearMap.ker (cechCoefficients (K:=K))) = 2 := by
  rw [(cechQuotientEquiv (K:=K)).finrank_eq, Module.finrank_prod]
  simp

#print axioms chartBasis
#print axioms root_sq
#print axioms rescaleEquiv_root
#print axioms reverse_laurent
#print axioms overlapAlgebra
#print axioms cech_constant_coboundary
#print axioms cech_coordinates
#print axioms cech_coboundary_iff
#print axioms cech_coefficients_surjective
#print axioms cech_mem_ker
#print axioms cech_finrank

end

end OMA.SemiMagicCubes.WholeSquareSpectralSexticAtlas
