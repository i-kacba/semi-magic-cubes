import WholeSquareHermitePade

/-! Uniform real bounds from the multipoint branch-cut integral. -/
namespace OMA.SemiMagicCubes.WholeSquareHermitePade

open MeasureTheory Set

noncomputable def contourKernel {m : ℕ} (t : Fin (m+1) → ℝ) (u : Fin (m+1))
    (k : ℕ) (w : ℝ) : ℝ :=
  (w / ∏ j, (w+t j))^k * (w^((1:ℝ)/3)/(w+t u))

private theorem kernel_nonneg {m k : ℕ} {t : Fin (m+1) → ℝ}
    (tp : ∀ j, (1:ℝ)/64 ≤ t j) (u : Fin (m+1)) {w : ℝ} (wp : 0 ≤ w) :
    0 ≤ contourKernel t u k w := by
  have pos (j) : 0 < w+t j := by linarith only [wp,tp j]
  unfold contourKernel
  exact mul_nonneg (pow_nonneg (div_nonneg wp (Finset.prod_nonneg fun j _ => (pos j).le)) _)
    (div_nonneg (Real.rpow_nonneg wp _) (pos u).le)

private theorem kernel_lower {m k : ℕ} {t : Fin (m+1) → ℝ}
    (tp : ∀ j, (1:ℝ)/64 ≤ t j) (th : ∀ j, t j ≤ 2) (u : Fin (m+1))
    {w : ℝ} (w₁ : 1 ≤ w) (w₂ : w ≤ 2) :
    1/(4*(4:ℝ)^((m+1)*k)) ≤ contourKernel t u k w := by
  have wp (j) : 0 < w+t j := by linarith only [w₁,tp j]
  have hi (j) : w+t j ≤ 4 := by linarith only [w₂, th j]
  have prodps : 0 < ∏ j, (w+t j) := Finset.prod_pos fun j _ => wp j
  have f : ∏ j, (w+t j) ≤ (4:ℝ)^(m+1) := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin (m+1) => (4:ℝ))
      (fun j _ => (wp j).le) (fun j _ => hi j)
  have a : 1/(4:ℝ)^(m+1) ≤ w/(∏ j, (w+t j)) :=
    (div_le_div_of_nonneg_left (by norm_num) prodps f).trans
      (div_le_div_of_nonneg_right w₁ prodps.le)
  have b : (1:ℝ)/4 ≤ w^((1:ℝ)/3)/(w+t u) :=
    (div_le_div_of_nonneg_left (by norm_num) (wp u) (hi u)).trans
      (div_le_div_of_nonneg_right (Real.one_le_rpow w₁ (by norm_num)) (wp u).le)
  calc
    _ = (1/(4:ℝ)^(m+1))^k * (1/4) := by rw [div_pow, one_pow, ← pow_mul]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) a _) b (by positivity)
      (pow_nonneg (div_nonneg (by linarith only [w₁]) prodps.le) _)

private theorem kernel_small {m k : ℕ} {t : Fin (m+1) → ℝ}
    (tp : ∀ j, (1:ℝ)/64 ≤ t j) (u : Fin (m+1)) {w : ℝ} (wp : 0 < w) (w₁ : w ≤ 1) :
    contourKernel t u k w ≤ 64*(64:ℝ)^(m*k) := by
  have pos (j) : 0 < w+t j := by linarith only [wp,tp j]
  have prodps : 0 < ∏ j, (w+t j) := Finset.prod_pos fun j _ => pos j
  have f : ((1:ℝ)/64)^m ≤ ∏ j : Fin m, (w+t j.succ) := by
    simpa [div_pow] using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => (1:ℝ)/64)
      (g := fun j => w+t j.succ) (fun _ _ => by norm_num) (fun j _ => by linarith only [wp,tp j.succ])
  have low : w*((1:ℝ)/64)^m ≤ ∏ j, (w+t j) := by
    rw [Fin.prod_univ_succ]
    exact mul_le_mul (by linarith only [tp 0]) f (by positivity) (pos 0).le
  have a : w/(∏ j, (w+t j)) ≤ (64:ℝ)^m := by
    apply (div_le_iff₀ prodps).mpr
    have e : (64:ℝ)^m * (w*(1/64)^m) = w := by
      rw [mul_left_comm, ← mul_pow]
      norm_num
    exact e.symm.le.trans (mul_le_mul_of_nonneg_left low (by positivity))
  have b : w^((1:ℝ)/3)/(w+t u) ≤ 64 := by
    apply (div_le_iff₀ (pos u)).mpr
    have h := Real.rpow_le_rpow wp.le w₁ (by norm_num : (0:ℝ) ≤ 1/3)
    rw [Real.one_rpow] at h
    linarith only [h,wp,tp u]
  unfold contourKernel
  calc
    _ ≤ ((64:ℝ)^m)^k * 64 := mul_le_mul (pow_le_pow_left₀ (div_nonneg wp.le prodps.le) a _) b
      (div_nonneg (Real.rpow_nonneg wp.le _) (pos u).le) (by positivity)
    _ = _ := by rw [← pow_mul, mul_comm]

private theorem kernel_tail {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k) {t : Fin (m+1) → ℝ}
    (tp : ∀ j, (1:ℝ)/64 ≤ t j) (u : Fin (m+1)) {w : ℝ} (w₁ : 1 < w) :
    contourKernel t u k w ≤ w^(-2:ℝ) := by
  have wp : 0 < w := zero_lt_one.trans w₁
  have pos (j) : 0 < w+t j := by linarith only [wp,tp j]
  have prodps : 0 < ∏ j, (w+t j) := Finset.prod_pos fun j _ => pos j
  have f : w^(m+1) ≤ ∏ j, (w+t j) := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin (m+1) => w)
      (g := fun j => w+t j) (fun _ _ => wp.le) (fun j _ => by linarith only [tp j])
  have f₃ : w^3 ≤ ∏ j, (w+t j) := (pow_le_pow_right₀ w₁.le (by omega : 3 ≤ m+1)).trans f
  have a : w/(∏ j, (w+t j)) ≤ 1/w^2 := by
    apply (div_le_div_iff₀ prodps (pow_pos wp 2)).mpr
    linarith only [f₃]
  have a₁ : w/(∏ j, (w+t j)) ≤ 1 := a.trans
    ((div_le_iff₀ (pow_pos wp 2)).mpr (by nlinarith only [w₁]))
  have a₀ : 0 ≤ w/(∏ j, (w+t j)) := div_nonneg wp.le prodps.le
  have ak : (w/(∏ j, (w+t j)))^k ≤ w/(∏ j, (w+t j)) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left a₀ (pow_le_one₀ a₀ a₁)
  have b : w^((1:ℝ)/3)/(w+t u) ≤ 1 := by
    apply (div_le_iff₀ (pos u)).mpr
    have h := Real.rpow_le_rpow_of_exponent_le w₁.le (by norm_num : (1:ℝ)/3 ≤ 1)
    rw [Real.rpow_one] at h
    linarith only [h,tp u]
  unfold contourKernel
  rw [Real.rpow_neg wp.le, Real.rpow_two, ← one_div]
  exact (mul_le_of_le_one_right (pow_nonneg a₀ _) b).trans (ak.trans a)

/-- The integral is supplied by the cited contour formula. Its uniform constants
    follow from the physical separation interval and a quadratic tail bound. -/
theorem contour_integral_bounds {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (t : Fin (m+1) → ℝ) (tp : ∀ j, (1:ℝ)/64 ≤ t j) (th : ∀ j, t j ≤ 2) (u : Fin (m+1))
    (int : IntegrableOn (contourKernel t u k) (Ioi 0)) :
    1/(4*(4:ℝ)^((m+1)*k)) ≤ (∫ w in Ioi 0, contourKernel t u k w) ∧
      (∫ w in Ioi 0, contourKernel t u k w) ≤ 66*(64:ℝ)^(m*k) := by
  have sub : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun _ hw => zero_lt_one.trans hw.1
  have ae : 0 ≤ᵐ[volume.restrict (Ioi 0)] contourKernel t u k := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall fun _ hw => kernel_nonneg tp u (mem_Ioi.mp hw).le
  have lo := setIntegral_ge_of_const_le_real measurableSet_Ioc (by simp : volume (Ioc (1:ℝ) 2) ≠ ⊤)
    (fun _ hw => kernel_lower tp th u hw.1.le hw.2) (int.mono_set sub)
  rw [Real.volume_real_Ioc_of_le (by norm_num), show (2:ℝ)-1=1 by norm_num, mul_one] at lo
  refine ⟨lo.trans (setIntegral_mono_set int ae (Filter.Eventually.of_forall sub)), ?_⟩
  have front := int.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have tail := int.mono_set (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num))
  have small := setIntegral_mono_on front (integrableOn_const (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤))
    measurableSet_Ioc (fun _ hw => kernel_small tp u hw.1 hw.2)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), sub_zero, one_smul] at small
  have exp : (-2:ℝ) < -1 := by norm_num
  have far := setIntegral_mono_on tail ((integrableOn_Ioi_rpow_iff (by norm_num : 0 < (1:ℝ))).mpr exp)
    measurableSet_Ioi (fun _ hw => kernel_tail hm hk tp u hw)
  rw [integral_Ioi_rpow_of_lt exp (by norm_num : 0 < (1:ℝ))] at far
  norm_num at far
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi front tail]
  have lift := pow_le_pow_right₀ (by norm_num : 1 ≤ (64:ℝ)) (Nat.zero_le (m*k))
  rw [pow_zero] at lift
  linarith only [small,far,lift]

theorem contour_remainder_bounds {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (t : Fin (m+1) → ℝ) (tp : ∀ j, (1:ℝ)/64 ≤ t j) (th : ∀ j, t j ≤ 2) (u : Fin (m+1))
    (int : IntegrableOn (contourKernel t u k) (Ioi 0)) {D R : ℝ} (dp : 0 < D)
    (formula : |R| = (Real.sin (Real.pi/3)/Real.pi)/D^((m+1)*k) *
      (∫ w in Ioi 0, contourKernel t u k w)) :
    1/(20*(4*D)^((m+1)*k)) ≤ |R| ∧ |R| ≤ 66*(64:ℝ)^(m*k)/D^((m+1)*k) := by
  have low : (1:ℝ)/5 ≤ Real.sin (Real.pi/3)/Real.pi := by
    rw [Real.sin_pi_div_three]
    apply (le_div_iff₀ Real.pi_pos).mpr
    have h := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 8/5)).mpr (by norm_num : ((8:ℝ)/5)^2 < 3)
    linarith only [h, Real.pi_lt_four]
  have high : Real.sin (Real.pi/3)/Real.pi ≤ 1 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith only [Real.sin_le_one (Real.pi/3), Real.pi_gt_three]
  have intb := contour_integral_bounds hm hk t tp th u int
  have s0 : 0 ≤ Real.sin (Real.pi/3)/Real.pi := (by norm_num : 0 ≤ (1:ℝ)/5).trans low
  rw [formula]
  constructor
  · calc
      _ = ((1:ℝ)/5/D^((m+1)*k))*(1/(4*(4:ℝ)^((m+1)*k))) := by
        rw [mul_pow]
        ring
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right low (by positivity)) intb.1
        (by positivity) (div_nonneg s0 (by positivity))
  · calc
      _ ≤ (1/D^((m+1)*k))*(66*(64:ℝ)^(m*k)) :=
        mul_le_mul (div_le_div_of_nonneg_right high (by positivity)) intb.2
          ((by positivity : 0 ≤ 1/(4*(4:ℝ)^((m+1)*k))).trans intb.1) (by positivity)
      _ = _ := by ring

#print axioms contour_integral_bounds
#print axioms contour_remainder_bounds
end OMA.SemiMagicCubes.WholeSquareHermitePade
