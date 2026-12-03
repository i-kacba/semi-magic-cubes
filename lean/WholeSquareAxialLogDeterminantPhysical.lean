import WholeSquareAxialLogDeterminant

/-! Compact substitution for the actual unnormalized tail integral. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantPhysical

open Set MeasureTheory WholeSquareAxialLogDeterminant
open scoped Matrix

noncomputable section

def kernel (a b v : ℝ) : ℝ := ((v+a)*(v+b)) ^ (-(2/3):ℝ)
def tail (a b c : ℝ) : ℝ := ∫ v in Ioi c, kernel a b v
def cut (A c : ℝ) : ℝ := (c + A) ^ (-(1/3):ℝ)

private theorem inverse_left {q : ℝ} (hq : 0 < q) :
    (q ^ (-(1/3):ℝ)) ^ (-3:ℝ) = q := by
  rw [← Real.rpow_mul hq.le]
  norm_num

private theorem cut_pos {A c : ℝ} (h : 0 < c+A) : 0 < cut A c :=
  Real.rpow_pos_of_pos h _

private theorem cut_decreases {A c C : ℝ} (h : 0 < c+A) (hc : c < C) :
    cut A C < cut A c :=
  Real.rpow_lt_rpow_of_neg h (by linarith) (by norm_num)

private theorem pullback {A a b t : ℝ} (htt : 0 < t) (ha : A ≤ a) (hb : A ≤ b) :
    |(-3:ℝ) * t ^ (-4:ℝ)| * kernel a b (t ^ (-3:ℝ) - A) =
      3 * ((1+(a-A)*t^3)*(1+(b-A)*t^3)) ^ (-(2/3):ℝ) := by
  have act (x : ℝ) : t ^ (-3:ℝ) - A + x =
      t ^ (-3:ℝ) * (1+(x-A)*t^3) := by
    rw [show (-3:ℝ) = -(3:ℝ) by norm_num, Real.rpow_neg htt.le]
    norm_num
    field_simp [htt.ne']
    ring
  have ht3 := Real.rpow_pos_of_pos htt (-3:ℝ)
  have ht4 := Real.rpow_pos_of_pos htt (-4:ℝ)
  have hab : 0 < (1+(a-A)*t^3)*(1+(b-A)*t^3) := by
    have := sub_nonneg.mpr ha
    have := sub_nonneg.mpr hb
    positivity
  unfold kernel
  rw [act a, act b]
  rw [show t^(-3:ℝ) * (1+(a-A)*t^3) * (t^(-3:ℝ) * (1+(b-A)*t^3)) =
      (t^(-3:ℝ)*t^(-3:ℝ))*((1+(a-A)*t^3)*(1+(b-A)*t^3)) by ring]
  rw [Real.mul_rpow (mul_nonneg ht3.le ht3.le) hab.le, ← Real.rpow_add htt,
    ← Real.rpow_mul htt.le]
  rw [show ((-3:ℝ) + -3) * -(2/3) = 4 by norm_num]
  rw [abs_mul, abs_of_pos ht4, show |(-3:ℝ)| = 3 by norm_num]
  rw [show (-4:ℝ) = -(4:ℝ) by norm_num, Real.rpow_neg htt.le]
  field_simp [(Real.rpow_pos_of_pos htt 4).ne']

/-- The compact interval integral equals the actual tail on (c,∞), including its infinite endpoint. -/
theorem tail_change_variable {A a b c : ℝ} (hc : 0 < c+A) (ha : A ≤ a) (hb : A ≤ b) :
    tail a b c =
      ∫ t in 0..cut A c, 3 * ((1+(a-A)*t^3)*(1+(b-A)*t^3)) ^ (-(2/3):ℝ) := by
  let f (t : ℝ) := t ^ (-3:ℝ) - A
  let s := cut A c
  have hp : 0 < s := cut_pos hc
  have hf : f s = c := by
    dsimp [f, s, cut]
    rw [inverse_left hc]
    ring
  have hanti : StrictAntiOn f (Ioi 0) := by
    intro x hx y _ hxy
    exact sub_lt_sub_right (Real.rpow_lt_rpow_of_neg hx hxy (by norm_num)) _
  have image : f '' Ioo 0 s = Ioi c := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      change c < f t
      rw [← hf]
      exact hanti ht.1 hp ht.2
    · intro hv
      have hvp : 0 < v+A := by linarith only [hc, (show c < v from hv)]
      have ht := cut_pos hvp
      refine ⟨cut A v, ⟨ht, cut_decreases hc hv⟩, ?_⟩
      dsimp [f, cut]
      rw [inverse_left hvp]
      ring
  have change_var := integral_image_eq_integral_abs_deriv_smul (s := Ioo 0 s)
    (f := f) (f' := fun t => (-3:ℝ)*t^(-4:ℝ)) measurableSet_Ioo
    (fun t ht => by
      have H := (Real.hasDerivAt_rpow_const (x := t) (p := (-3:ℝ)) (Or.inl ht.1.ne')).sub_const A
      rw [show (-3:ℝ)-1 = -4 by norm_num] at H
      exact H.hasDerivWithinAt)
    (hanti.injOn.mono Ioo_subset_Ioi_self) (kernel a b)
  rw [image] at change_var
  unfold tail
  rw [change_var, intervalIntegral.integral_of_le hp.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => pullback ht.1 ha hb)

/-- The three physical rows, in omitted-index order. -/
def physicalMatrix (A B D c C : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ![tail B D, tail A D, tail A B] i (![0, c, C] j)

theorem physicalMatrix_eq_compact {A B D c C : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hBD : B ≤ D)
    (hc : 0 ≤ c) (hC : 0 ≤ C) :
    physicalMatrix A B D c C =
      compactMatrix (B-A) (D-A) ![cut A 0, cut A c, cut A C] := by
  have hAD := hAB.trans hBD
  have hd : 0 ≤ B-A := sub_nonneg.mpr hAB
  have he : 0 ≤ D-A := sub_nonneg.mpr hAD
  have integrate (v : ℝ) (hv : 0 ≤ v) (i : Fin 3) :
      ![tail B D, tail A D, tail A B] i v =
        ∫ t in 0..cut A v, weight (B-A) (D-A) t *
          (![1, shape (B-A) (t^3), shape (D-A) (t^3)] i) := by
    have hp : 0 < v+A := by positivity
    have hcut := cut_pos hp
    have alg (t : ℝ) (ht : t ∈ Ioo 0 (cut A v)) :
        3 * (((![1+(B-A)*t^3, 1, 1] i) * (![1+(D-A)*t^3, 1+(D-A)*t^3,
           1+(B-A)*t^3] i)) ^ (-(2/3):ℝ)) =
        weight (B-A) (D-A) t * (![1, shape (B-A) (t^3), shape (D-A) (t^3)] i) := by
      have hd' : 0 < 1+(B-A)*t^3 := by have := ht.1; positivity
      have he' : 0 < 1+(D-A)*t^3 := by have := ht.1; positivity
      have p := Real.rpow_pos_of_pos hd' (2/3:ℝ)
      have q := Real.rpow_pos_of_pos he' (2/3:ℝ)
      have cancel (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) : 3*q⁻¹ = (3/(p*q))*p := by
        field_simp
      fin_cases i
      · change 3 * (((1+(B-A)*t^3)*(1+(D-A)*t^3)) ^ (-(2/3):ℝ)) = _
        rw [Real.rpow_neg (mul_nonneg hd'.le he'.le), Real.mul_rpow hd'.le he'.le]
        simp [shape, weight, div_eq_mul_inv]
      · change 3 * ((1*(1+(D-A)*t^3)) ^ (-(2/3):ℝ)) =
          weight (B-A) (D-A) t * shape (B-A) (t^3)
        rw [one_mul, Real.rpow_neg he'.le]
        exact cancel _ _ p.ne' q.ne'
      · change 3 * ((1*(1+(B-A)*t^3)) ^ (-(2/3):ℝ)) =
          weight (B-A) (D-A) t * shape (D-A) (t^3)
        rw [one_mul, Real.rpow_neg hd'.le]
        simpa only [weight, shape, mul_comm ((1+(D-A)*t^3)^(2/3:ℝ))
          ((1+(B-A)*t^3)^(2/3:ℝ))] using cancel _ _ q.ne' p.ne'
    fin_cases i
    · change tail B D v = _
      rw [tail_change_variable hp hAB hAD]
      exact intervalIntegral.integral_congr_Ioo_of_le hcut.le (fun t ht => alg t ht)
    · change tail A D v = _
      rw [tail_change_variable hp le_rfl hAD]
      exact intervalIntegral.integral_congr_Ioo_of_le hcut.le (fun t ht => by simpa using alg t ht)
    · change tail A B v = _
      rw [tail_change_variable hp le_rfl hAB]
      exact intervalIntegral.integral_congr_Ioo_of_le hcut.le (fun t ht => by simpa using alg t ht)
  ext i j
  fin_cases j
  · exact integrate 0 le_rfl i
  · exact integrate c hc i
  · exact integrate C hC i

theorem physicalMatrix_det_ne_zero {A B D c C : ℝ} (hA : 0 < A) (hAB : A < B) (hBD : B < D)
    (hc : 0 < c) (hC : c < C) : (physicalMatrix A B D c C).det ≠ 0 := by
  have hcA : 0 < c+A := by positivity
  have hCA : 0 < C+A := by linarith
  rw [physicalMatrix_eq_compact hA hAB.le hBD.le hc.le (hc.trans hC).le]
  have rev : compactMatrix (B-A) (D-A) ![cut A 0, cut A c, cut A C] =
      (compactMatrix (B-A) (D-A) ![cut A C, cut A c, cut A 0]).submatrix
        (Equiv.refl (Fin 3)) Fin.revPerm := by
    ext i j
    fin_cases j <;> rfl
  rw [rev, ← abs_pos]
  simp only [Matrix.abs_det_submatrix_equiv_equiv, abs_pos]
  exact compactMatrix_det_ne_zero (sub_pos.mpr hAB) (sub_lt_sub_right hBD A) (cut_pos hCA)
    (cut_decreases hcA hC) (cut_decreases (by simpa using hA) hc)

end

#print axioms tail_change_variable
#print axioms physicalMatrix_det_ne_zero

end OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantPhysical
