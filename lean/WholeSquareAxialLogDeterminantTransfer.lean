import WholeSquareAxialLogDeterminantPhysical

/-! Arithmetic and physical-tail transfers for the three-gap determinant. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantTransfer

open Set MeasureTheory
open scoped Matrix

/-- A period multiple formed from three strictly ordered lifts vanishes when
each absolute prefix sum of the integer coefficients is at most three. -/
theorem prefix_winding_zero {u v w T : ℝ} (hw : 0 < w) (hwv : w < v) (hvu : v < u)
    (huT : 3 * u < T) {a b c k : ℤ}
    (ha : |a| ≤ 3) (hab : |a+b| ≤ 3) (habc : |a+b+c| ≤ 3)
    (h : (a:ℝ)*u + (b:ℝ)*v + (c:ℝ)*w = (k:ℝ)*T) : k = 0 := by
  have ha' : |(a:ℝ)| ≤ 3 := by exact_mod_cast ha
  have hab' : |(a:ℝ)+b| ≤ 3 := by exact_mod_cast hab
  have habc' : |(a:ℝ)+b+c| ≤ 3 := by exact_mod_cast habc
  have hT : 0 < T := by linarith
  have abs_bound (q t : ℝ) (hq : |q| ≤ 3) (ht : 0 ≤ t) : |q*t| ≤ 3*t := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right hq ht
  have htel : (a:ℝ)*u + (b:ℝ)*v + (c:ℝ)*w =
      a*(u-v) + ((a:ℝ)+b)*(v-w) + ((a:ℝ)+b+c)*w := by ring
  have hsum : |(k:ℝ)*T| ≤ 3*u := by
    rw [← h, htel]
    calc
      _ ≤ |(a:ℝ)*(u-v) + ((a:ℝ)+b)*(v-w)| + |((a:ℝ)+b+c)*w| :=
        abs_add_le _ _
      _ ≤ (|(a:ℝ)*(u-v)| + |((a:ℝ)+b)*(v-w)|) + |((a:ℝ)+b+c)*w| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (3*(u-v) + 3*(v-w)) + 3*w := by
        exact add_le_add
          (add_le_add (abs_bound _ _ ha' (sub_nonneg.mpr hvu.le))
            (abs_bound _ _ hab' (sub_nonneg.mpr hwv.le))) (abs_bound _ _ habc' hw.le)
      _ = 3*u := by ring
  have hk : |(k:ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos hT] at hsum
    by_contra! hbad
    have H := mul_le_mul_of_nonneg_right hbad hT.le
    linarith only [H, hsum, huT]
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast hk)

private theorem abs_minor_le {a b c d B : ℝ}
    (ha : a ∈ Icc 0 B) (hb : b ∈ Icc 0 B) (hc : c ∈ Icc 0 B) (hd : d ∈ Icc 0 B) :
    |a*b-c*d| ≤ B^2 := by
  have hab := mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)
  have hcd := mul_le_mul hc.2 hd.2 hd.1 (hc.1.trans hc.2)
  exact abs_le.mpr ⟨by nlinarith only [hcd, mul_nonneg ha.1 hb.1],
    by nlinarith only [hab, mul_nonneg hc.1 hd.1]⟩

private theorem abs_adjugate_le {M : Matrix (Fin 3) (Fin 3) ℝ} {B : ℝ}
    (h : ∀ i j, M i j ∈ Icc 0 B) (i j : Fin 3) : |M.adjugate i j| ≤ B^2 := by
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> first
    | exact abs_minor_le (h _ _) (h _ _) (h _ _) (h _ _)
    | change |-(_ * _) + _ * _| ≤ B^2
      rw [neg_add_eq_sub]
      exact abs_minor_le (h _ _) (h _ _) (h _ _) (h _ _)

/-- A signed determinant lower bound and a common entry bound control every coefficient
by the largest residual. Use the same theorem on the transpose for a left relation. -/
theorem residual_lower {M : Matrix (Fin 3) (Fin 3) ℝ} {B δ R : ℝ} {n : Fin 3 → ℝ}
    (hM : ∀ i j, M i j ∈ Icc 0 B) (hd : δ ≤ |M.det|)
    (hR : ∀ i, |(M *ᵥ n) i| ≤ R) (j : Fin 3) : δ * |n j| ≤ 3*B^2*R := by
  have adj : (M.adjugate *ᵥ (M *ᵥ n)) j = M.det * n j := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have mul_bound (i : Fin 3) : |M.adjugate j i * (M *ᵥ n) i| ≤ B^2*R := by
    rw [abs_mul]
    exact mul_le_mul (abs_adjugate_le hM _ _) (hR _) (abs_nonneg _) (sq_nonneg _)
  calc
    _ ≤ |M.det| * |n j| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    _ = |M.adjugate j 0 * (M *ᵥ n) 0 + M.adjugate j 1 * (M *ᵥ n) 1 +
        M.adjugate j 2 * (M *ᵥ n) 2| := by
      rw [← abs_mul, ← adj, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    _ ≤ (|M.adjugate j 0 * (M *ᵥ n) 0| + |M.adjugate j 1 * (M *ᵥ n) 1|) +
        |M.adjugate j 2 * (M *ᵥ n) 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 3*B^2*R := by linarith only [mul_bound 0, mul_bound 1, mul_bound 2]

noncomputable def halfDensity (d t : ℝ) : ℝ := (1+d*t^3) ^ (-(2/3) : ℝ)

private theorem halfDensity_pos {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    0 < halfDensity d t :=
  Real.rpow_pos_of_pos (by positivity) _

/-- The endpoint Jacobian for the common half-mass interval on gaps (0,d) and
(0,e) has positive determinant with column order (lower, upper). -/
theorem half_mass_transverse {d e x y : ℝ} (hd : 0 ≤ d) (hde : d < e)
    (hx : 0 ≤ x) (hxy : x < y) :
    0 < halfDensity d y * halfDensity e x - halfDensity d x * halfDensity e y := by
  have he := hd.trans hde.le
  have hy := hx.trans hxy.le
  have cmp (t : ℝ) (ht : 0 ≤ t) :
      halfDensity e t / halfDensity d t = ((1+d*t^3)/(1+e*t^3))^(2/3:ℝ) := by
    have dt : 0 < 1+d*t^3 := by positivity
    have et : 0 < 1+e*t^3 := by positivity
    unfold halfDensity
    rw [Real.rpow_neg dt.le, Real.rpow_neg et.le, Real.div_rpow dt.le et.le]
    simp [div_eq_mul_inv, mul_comm]
  have hr : (1+d*y^3)/(1+e*y^3) < (1+d*x^3)/(1+e*x^3) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have hp := pow_lt_pow_left₀ hxy hx (show (3:ℕ) ≠ 0 by decide)
    nlinarith only [mul_pos (sub_pos.mpr hde) (sub_pos.mpr hp)]
  have hs : halfDensity e y / halfDensity d y < halfDensity e x / halfDensity d x := by
    rw [cmp y hy, cmp x hx]
    exact Real.rpow_lt_rpow (by positivity) hr (by norm_num)
  apply sub_pos.mpr
  simpa only [mul_comm] using
    (div_lt_div_iff₀ (halfDensity_pos hd hy) (halfDensity_pos hd hx)).1 hs


open WholeSquareAxialLogDeterminantPhysical

/-- The arithmetic transfer on the physical matrix. Each real period and its winding
number are inputs from the row's Abel–Jacobi identification. -/
theorem physical_prefix_relation {A B D c C : ℝ} (hA : 0 < A) (hAB : A < B) (hBD : B < D)
    (hc : 0 < c) (hC : c < C) {a b d : ℤ}
    (ha : |a| ≤ 3) (hab : |a+b| ≤ 3) (habd : |a+b+d| ≤ 3)
    (period : Fin 3 → ℝ) (wind : Fin 3 → ℤ)
    (order : ∀ i, let M := physicalMatrix A B D c C
      0 < M i 2 ∧ M i 2 < M i 1 ∧ M i 1 < M i 0 ∧ 3 * M i 0 < period i)
    (rel : ∀ i, let M := physicalMatrix A B D c C
      (a:ℝ)*M i 0 + (b:ℝ)*M i 1 + (d:ℝ)*M i 2 = (wind i:ℝ)*period i) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  let M := physicalMatrix A B D c C
  have residual : M *ᵥ ![(a:ℝ), (b:ℝ), (d:ℝ)] = 0 := by
    funext i
    obtain ⟨p, q, r, s⟩ := order i
    have wi := prefix_winding_zero p q r s ha hab habd (rel i)
    have h := rel i
    simp only [wi, Int.cast_zero, zero_mul] at h
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    change M i 0 * (a:ℝ) + M i 1 * (b:ℝ) + M i 2 * (d:ℝ) = 0
    simpa only [mul_comm] using h
  have all := Matrix.eq_zero_of_mulVec_eq_zero
    (physicalMatrix_det_ne_zero hA hAB hBD hc hC) residual
  have a₀ : (a:ℝ) = 0 := congrFun all 0
  have b₀ : (b:ℝ) = 0 := congrFun all 1
  have d₀ : (d:ℝ) = 0 := congrFun all 2
  exact ⟨by exact_mod_cast a₀, by exact_mod_cast b₀, by exact_mod_cast d₀⟩


private theorem tail_entry_bound {A a b c : ℝ} (hA : 1 ≤ A)
    (ha : A ≤ a) (hb : A ≤ b) (hc : 0 ≤ c) : tail a b c ∈ Icc 0 3 := by
  have hcA : 0 < c+A := by linarith
  have hp : 0 < cut A c := Real.rpow_pos_of_pos hcA _
  have hs : cut A c ≤ 1 := by
    unfold cut
    simpa only [Real.one_rpow] using
      (Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num) (show 1≤c+A by linarith)
        (show (-(1/3):ℝ) ≤ 0 by norm_num))
  let p (t : ℝ) := (1+(a-A)*t^3)*(1+(b-A)*t^3)
  let f (t : ℝ) := 3 * p t ^ (-(2/3):ℝ)
  have p1 (t : ℝ) (ht : 0 ≤ t) : 1 ≤ p t := by
    have H₁ : 1 ≤ 1+(a-A)*t^3 := by linarith only [mul_nonneg (sub_nonneg.mpr ha) (pow_nonneg ht 3)]
    have H₂ : 1 ≤ 1+(b-A)*t^3 := by linarith only [mul_nonneg (sub_nonneg.mpr hb) (pow_nonneg ht 3)]
    calc
      1 = (1:ℝ)*1 := by norm_num
      _ ≤ p t := mul_le_mul H₁ H₂ (by norm_num) (by linarith)
  have f0 (t : ℝ) (ht : t ∈ Icc 0 (cut A c)) : 0 ≤ f t :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [p1 t ht.1]) _)
  have f3 (t : ℝ) (ht : t ∈ Icc 0 (cut A c)) : f t ≤ 3 := by
    have h := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num) (p1 t ht.1)
      (show (-(2/3):ℝ) ≤ 0 by norm_num)
    simpa only [Real.one_rpow, mul_one] using mul_le_mul_of_nonneg_left h (show (0:ℝ)≤3 by norm_num)
  have hpcont : Continuous p := by unfold p; fun_prop
  have hfc : ContinuousOn f (Icc 0 (cut A c)) := continuousOn_const.mul
    (hpcont.continuousOn.rpow_const (fun t ht => Or.inl (by linarith [p1 t ht.1])))
  have hi : IntervalIntegrable f volume 0 (cut A c) :=
    hfc.intervalIntegrable_of_Icc hp.le
  have eq : tail a b c = ∫ t in 0..cut A c, f t := tail_change_variable hcA ha hb
  rw [eq]
  constructor
  · exact intervalIntegral.integral_nonneg hp.le f0
  · calc
      _ ≤ ∫ _ in 0..cut A c, (3:ℝ) :=
        intervalIntegral.integral_mono_on hp.le hi (intervalIntegrable_const) f3
      _ ≤ 3 := by rw [intervalIntegral.integral_const]; dsimp; nlinarith only [hs]

/-- At every integral grid height the analytic determinant lower bound transfers
to the residual with the explicit universal cofactor constant 27. -/
theorem physical_residual_at_height {A B D c C δ R : ℝ} {n : Fin 3 → ℝ}
    (hA : 1 ≤ A) (hAB : A ≤ B) (hBD : B ≤ D) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hδ : δ ≤ |(physicalMatrix A B D c C).det|)
    (hR : ∀ i, |(physicalMatrix A B D c C *ᵥ n) i| ≤ R) (j : Fin 3) :
    δ * |n j| ≤ 27 * R := by
  have hM : ∀ i j, physicalMatrix A B D c C i j ∈ Icc 0 3 := by
    have row {u : ℝ} (hu : 0 ≤ u) (i : Fin 3) :
        ![tail B D, tail A D, tail A B] i u ∈ Icc 0 3 := by
      fin_cases i
      · exact tail_entry_bound hA hAB (hAB.trans hBD) hu
      · exact tail_entry_bound hA le_rfl (hAB.trans hBD) hu
      · exact tail_entry_bound hA le_rfl hAB hu
    intro i j
    fin_cases j
    · exact row le_rfl i
    · exact row hc i
    · exact row hC i
  have h := residual_lower hM hδ hR j
  nlinarith only [h]

#print axioms prefix_winding_zero
#print axioms physical_prefix_relation
#print axioms residual_lower
#print axioms physical_residual_at_height
#print axioms half_mass_transverse

end OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantTransfer
