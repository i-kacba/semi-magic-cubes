import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Local inequalities for specialization of one row of a Chow form. -/
namespace OMA.SemiMagicCubes.WholeSquareChowSpecialization

open scoped BigOperators NNReal
open MeasureTheory

section FinitePlace

variable {K I J : Type*} [CommRing K] (v : AbsoluteValue K ℝ)

/-- The coefficient Gauss norm of a multivariate polynomial, with value zero
for the zero polynomial. -/
noncomputable def gauss (P : MvPolynomial I K) : ℝ≥0 :=
  P.support.sup (fun m => ⟨v (P.coeff m), apply_nonneg _ _⟩)

theorem coefficient_le_gauss (P : MvPolynomial I K) (m : I →₀ ℕ) :
    v (P.coeff m) ≤ gauss v P := by
  classical
  by_cases hm : m ∈ P.support
  · exact_mod_cast (Finset.le_sup (f := fun m => (⟨v (P.coeff m), apply_nonneg _ _⟩ : ℝ≥0)) hm)
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
    exact NNReal.zero_le_coe

theorem gauss_pos (P : MvPolynomial I K) (h : P ≠ 0) : 0 < (gauss v P : ℝ) := by
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr h
  exact (v.pos_iff.mpr (MvPolynomial.mem_support_iff.mp hm)).trans_le
    (coefficient_le_gauss v P m)

variable [Nontrivial K]

/-- Bound an actual polynomial evaluation from the nonarchimedean sizes of
its monomials. This permits arbitrary scalings of the evaluation row. -/
theorem evaluation_le (hv : IsNonarchimedean v) (P : MvPolynomial I K)
    (a : I → K) (B : ℝ) (B0 : 0 ≤ B)
    (terms : ∀ m ∈ P.support, v (P.coeff m) * (∏ i ∈ m.support, v (a i)^m i) ≤ B) :
    v (MvPolynomial.eval a P) ≤ B := by
  classical
  rw [MvPolynomial.eval_eq]
  by_cases h : P.support.Nonempty
  · apply (IsNonarchimedean.apply_sum_le_sup hv h).trans
    apply Finset.sup'_le
    intro m hm
    rw [map_mul]
    change v (P.coeff m) * v.toMonoidHom (∏ i ∈ m.support, a i^m i) ≤ B
    rw [map_prod]
    change v (P.coeff m) * (∏ i ∈ m.support, v (a i^m i)) ≤ B
    simpa only [map_pow] using terms m hm
  · have e := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [e] using B0

theorem evaluation_integral_row (hv : IsNonarchimedean v) (P : MvPolynomial I K)
    (a : I → K) (ha : ∀ i, v (a i) ≤ 1) :
    v (MvPolynomial.eval a P) ≤ gauss v P := by
  apply evaluation_le v hv P a _ NNReal.zero_le_coe
  intro m _
  have h : (∏ i ∈ m.support, v (a i)^m i) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => by positivity)
      (fun i _ => pow_le_one₀ (apply_nonneg _ _) (ha i))
  exact (mul_le_of_le_one_right (apply_nonneg _ _) h).trans (coefficient_le_gauss v P m)

theorem evaluation_scaled_row (hv : IsNonarchimedean v) (P : MvPolynomial I K)
    (a : I → K) (R : ℝ) (R0 : 0 ≤ R) (ha : ∀ i, v (a i) ≤ R)
    (d : ℕ) (degree : ∀ m ∈ P.support, (∑ i ∈ m.support, m i)=d) :
    v (MvPolynomial.eval a P) ≤ (gauss v P : ℝ)*R^d := by
  apply evaluation_le v hv P a _ (mul_nonneg NNReal.zero_le_coe (pow_nonneg R0 _))
  intro m hm
  have h : (∏ i ∈ m.support, v (a i)^m i) ≤ R^d := by
    rw [← degree m hm, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (apply_nonneg _ _) (ha i) _)
  exact mul_le_mul (coefficient_le_gauss v P m) h (by positivity) NNReal.zero_le_coe

/-- A polynomial in the second row, with polynomial coefficients in the first
row. The nested maximum is the Gauss norm in the two rows. -/
noncomputable def gaussTwo (P : MvPolynomial J (MvPolynomial I K)) : ℝ≥0 :=
  P.support.sup (fun m => gauss v (P.coeff m))

theorem specialize_integral_row (hv : IsNonarchimedean v)
    (P : MvPolynomial J (MvPolynomial I K)) (a : I → K) (ha : ∀ i, v (a i) ≤ 1) :
    gauss v (MvPolynomial.map (MvPolynomial.eval a) P) ≤ gaussTwo v P := by
  classical
  unfold gauss
  apply Finset.sup_le
  intro m _
  simp only [MvPolynomial.coeff_map]
  have h := evaluation_integral_row v hv (P.coeff m) a ha
  have b : gauss v (P.coeff m) ≤ gaussTwo v P := by
    by_cases hm : m ∈ P.support
    · exact Finset.le_sup (f := fun m => gauss v (P.coeff m)) hm
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      unfold gauss
      apply Finset.sup_le
      intro k hk
      simp at hk
  exact NNReal.coe_le_coe.mp (h.trans (NNReal.coe_le_coe.mpr b))

theorem log_specialize_integral_row (hv : IsNonarchimedean v)
    (P : MvPolynomial J (MvPolynomial I K)) (a : I → K) (ha : ∀ i, v (a i) ≤ 1)
    (proper : MvPolynomial.map (MvPolynomial.eval a) P ≠ 0) :
    Real.log (gauss v (MvPolynomial.map (MvPolynomial.eval a) P)) ≤
      Real.log (gaussTwo v P) :=
  Real.log_le_log (gauss_pos v _ proper)
    (NNReal.coe_le_coe.mpr (specialize_integral_row v hv P a ha))

end FinitePlace

section Archimedean

variable {I A Ω : Type*} [Fintype I] [MeasurableSpace Ω]

noncomputable def euclidean (a : I → ℂ) : ℝ := Real.sqrt (∑ i, ‖a i‖^2)

def linearForm (a z : I → ℂ) : ℂ := ∑ i, a i*z i

theorem linearForm_le (a z : I → ℂ) :
    ‖linearForm a z‖ ≤ euclidean a*euclidean z := by
  unfold linearForm euclidean
  calc
    _ ≤ ∑ i, ‖a i*z i‖ := norm_sum_le _ _
    _ = ∑ i, ‖a i‖*‖z i‖ := by simp only [norm_mul]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem log_norm_product (s : Finset A) (f : A → ℂ)
    (nz : ∀ i ∈ s, f i≠0) :
    Real.log ‖∏ i ∈ s, f i‖ = ∑ i ∈ s, Real.log ‖f i‖ := by
  rw [norm_prod, Real.log_prod]
  intro i hi
  exact norm_ne_zero_iff.mpr (nz i hi)

/-- At the archimedean place the integral of a log product is the sum of
the factor integrals. Nonvanishing is only needed almost everywhere. -/
theorem integral_log_norm_product (σ : Measure Ω) (s : Finset A) (f : A → Ω → ℂ)
    (nz : ∀ᵐ u ∂σ, ∀ i ∈ s, f i u≠0)
    (integ : ∀ i ∈ s, Integrable (fun u => Real.log ‖f i u‖) σ) :
    (∫ u, Real.log ‖∏ i ∈ s, f i u‖ ∂σ) =
      ∑ i ∈ s, ∫ u, Real.log ‖f i u‖ ∂σ := by
  rw [← integral_finsetSum s integ]
  apply integral_congr_ae
  exact nz.mono (fun u h => log_norm_product s (fun i => f i u) h)

/-- The archimedean specialization inequality for a fixed factored row.
The one-linear-form spherical mean is the input, with correction H_m/2. -/
theorem factored_row_specialization (σ : Measure Ω) (s : Finset A)
    (a : A → I → ℂ) (z : I → ℂ) (coord : Ω → I → ℂ) (correction : ℝ)
    (zn : 0 < euclidean z)
    (nz : ∀ i ∈ s, linearForm (a i) z≠0)
    (ae_nz : ∀ᵐ u ∂σ, ∀ i ∈ s, linearForm (a i) (coord u)≠0)
    (integ : ∀ i ∈ s, Integrable (fun u => Real.log ‖linearForm (a i) (coord u)‖) σ)
    (mean : ∀ i ∈ s, (∫ u, Real.log ‖linearForm (a i) (coord u)‖ ∂σ) =
       Real.log (euclidean (a i))-correction) :
    Real.log ‖∏ i ∈ s, linearForm (a i) z‖ ≤
      (∫ u, Real.log ‖∏ i ∈ s, linearForm (a i) (coord u)‖ ∂σ) +
        s.card*(Real.log (euclidean z)+correction) := by
  rw [log_norm_product s _ nz, integral_log_norm_product σ s _ ae_nz integ]
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have n : 0 < ‖linearForm (a i) z‖ := norm_pos_iff.mpr (nz i hi)
  have ap : 0 < euclidean (a i) :=
    pos_of_mul_pos_left (n.trans_le (linearForm_le (a i) z)) zn.le
  have h := Real.log_le_log n (linearForm_le (a i) z)
  rw [Real.log_mul ap.ne' zn.ne'] at h
  rw [mean i hi]
  linarith

theorem average_second_row (σ : Measure Ω) [IsProbabilityMeasure σ]
    (before after : Ω → ℝ) (credit : ℝ)
    (ib : Integrable before σ) (ia : Integrable after σ)
    (h : ∀ᵐ u ∂σ, after u ≤ before u+credit) :
    (∫ u, after u ∂σ) ≤ (∫ u, before u ∂σ)+credit := by
  have hh := integral_mono_ae ia (ib.add (integrable_const credit)) h
  simpa [integral_add ib (integrable_const credit)] using hh

theorem compare_double_mean [MeasurableSpace A] (σ : Measure Ω) [SFinite σ]
    (τ : Measure A) [IsProbabilityMeasure τ] (before : A × Ω → ℝ)
    (after : A → ℝ) (credit : ℝ) (ib : Integrable before (τ.prod σ))
    (ia : Integrable after τ)
    (h : ∀ᵐ v ∂τ, after v ≤ (∫ u, before (v,u) ∂σ)+credit) :
    (∫ v, after v ∂τ) ≤ (∫ w, before w ∂τ.prod σ)+credit := by
  rw [integral_prod before ib]
  exact average_second_row τ _ after credit ib.integral_prod_left ia h

/-- Combine the two archimedean rows. Factorizations may be chosen
independently for each second row. Only the original log functions need
to be jointly measurable and integrable. -/
theorem factored_double_specialization [MeasurableSpace A]
    (σ : Measure Ω) [SFinite σ] (τ : Measure A) [IsProbabilityMeasure τ]
    (before : A × Ω → ℂ) (after : A → ℂ) (coord : Ω → I → ℂ)
    (z : I → ℂ) (zn : 0 < euclidean z) (d : ℕ) (correction : ℝ)
    (ib : Integrable (fun w => Real.log ‖before w‖) (τ.prod σ))
    (ia : Integrable (fun v => Real.log ‖after v‖) τ)
    (rows : ∀ᵐ v ∂τ, ∃ a : Fin d → I → ℂ,
      (∀ᵐ u ∂σ, before (v,u)=∏ i, linearForm (a i) (coord u)) ∧
      after v=(∏ i, linearForm (a i) z) ∧
      (∀ i, linearForm (a i) z≠0) ∧
      (∀ᵐ u ∂σ, ∀ i, linearForm (a i) (coord u)≠0) ∧
      (∀ i, Integrable (fun u => Real.log ‖linearForm (a i) (coord u)‖) σ) ∧
      (∀ i, (∫ u, Real.log ‖linearForm (a i) (coord u)‖ ∂σ)=
        Real.log (euclidean (a i))-correction)) :
    (∫ v, Real.log ‖after v‖ ∂τ) ≤
      (∫ w, Real.log ‖before w‖ ∂τ.prod σ)+d*(Real.log (euclidean z)+correction) := by
  apply compare_double_mean σ τ _ _ _ ib ia
  filter_upwards [rows] with v hv
  obtain ⟨a, pre, post, nz, ae_nz, integ, mean⟩ := hv
  have h := factored_row_specialization σ Finset.univ a z coord correction zn
    (fun i _ => nz i) (ae_nz.mono fun u h i _ => h i) (fun i _ => integ i) (fun i _ => mean i)
  rw [post, integral_congr_ae (pre.mono fun u h => congrArg (fun x : ℂ => Real.log ‖x‖) h)]
  simpa only [Finset.card_univ, Fintype.card_fin] using h

end Archimedean

/-- Coefficients in Segre coordinates ordered as `w,v,z`. -/
def traceRow (i : Fin 3 × Fin 3 × Fin 3) : ℤ :=
  if i.1 ≠ 0 ∧ i.2.1 ≠ 0 ∧ i.2.2 ≠ 0 ∧ i ≠ (1,1,1) then 1 else 0

theorem trace_row_squared : (∑ i, (traceRow i)^2) = 7 := by decide

theorem trace_row_euclidean : euclidean (fun i => (traceRow i : ℂ)) = Real.sqrt 7 := by
  unfold euclidean
  congr 1
  have eq (i : Fin 3 × Fin 3 × Fin 3) : ‖(traceRow i : ℂ)‖^2=(traceRow i:ℝ)^2 := by
    unfold traceRow
    split <;> simp
  simp_rw [eq]
  exact_mod_cast trace_row_squared

/-- The scalar integral that evaluates the harmonic correction once the
squared first coordinate is known to have beta tail `(1-t)^m`. -/
theorem beta_tail_harmonic (m : ℕ) :
    (∫ t in (0:ℝ)..1, (1-(1-t)^m)/t) =
      ∑ j ∈ Finset.range m, (1:ℝ)/(j+1) := by
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ j ∈ Finset.range m, (1-t)^j := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      apply (div_eq_iff (ne_of_gt ht.1)).2
      have h := geom_sum_mul (1-t) m
      linear_combination h
    _ = ∑ j ∈ Finset.range m, ∫ t in (0:ℝ)..1, (1-t)^j := by
      apply intervalIntegral.integral_finsetSum
      intro j _
      exact ((continuous_const.sub continuous_id).pow j).intervalIntegrable _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∫ t in (1:ℝ)-1..1-0, t^j :=
          intervalIntegral.integral_comp_sub_left (f := fun t => t^j) 1
        _ = _ := by simp [integral_pow]

/-- Assemble finite-place Gauss comparisons and the archimedean means. The
correction for a point row cancels the credit from specialization. -/
theorem corrected_height_comparison {F A : Type*} (finite : Finset F) (arch : Finset A)
    (wf : F → ℝ) (wa : A → ℝ) (f g : F → ℝ) (a b : A → ℝ)
    (d correction logRow : ℝ)
    (wf0 : ∀ v ∈ finite, 0 ≤ wf v) (wa0 : ∀ v ∈ arch, 0 ≤ wa v)
    (mass : ∑ v ∈ arch, wa v = 1)
    (finite_le : ∀ v ∈ finite, g v ≤ f v)
    (arch_le : ∀ v ∈ arch, b v ≤ a v+d*(logRow+correction)) :
    (∑ v ∈ finite, wf v*g v)+(∑ v ∈ arch, wa v*b v)+d*correction ≤
      (∑ v ∈ finite, wf v*f v)+(∑ v ∈ arch, wa v*a v)+2*d*correction+d*logRow := by
  have fbound : (∑ v ∈ finite, wf v*g v) ≤ ∑ v ∈ finite, wf v*f v :=
    Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (finite_le v hv) (wf0 v hv))
  have abound : (∑ v ∈ arch, wa v*b v) ≤
      ∑ v ∈ arch, wa v*(a v+d*(logRow+correction)) :=
    Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (arch_le v hv) (wa0 v hv))
  simp only [mul_add, Finset.sum_add_distrib] at abound
  rw [← Finset.sum_mul, mass, one_mul, ← Finset.sum_mul, mass, one_mul] at abound
  linarith

#print axioms evaluation_le
#print axioms evaluation_scaled_row
#print axioms log_specialize_integral_row
#print axioms linearForm_le
#print axioms integral_log_norm_product
#print axioms factored_row_specialization
#print axioms factored_double_specialization
#print axioms trace_row_euclidean
#print axioms beta_tail_harmonic
#print axioms corrected_height_comparison

end OMA.SemiMagicCubes.WholeSquareChowSpecialization
