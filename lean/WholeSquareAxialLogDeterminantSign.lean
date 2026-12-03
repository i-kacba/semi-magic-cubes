import WholeSquareAxialLogDeterminantPhysical

/-! The sign of the physical determinant in omitted-index order. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantSign

open Set MeasureTheory WholeSquareAxialLogDeterminant WholeSquareAxialLogDeterminantPhysical

noncomputable section

private abbrev Vec := Fin 3 → ℝ
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def rows (u v w : Vec) : Mat := ![u,v,w]

private def shapeRate (d t : ℝ) : ℝ := (2/3:ℝ) * (1+d*t)^(-(1/3):ℝ)*d

private theorem shapeCont (d : ℝ) : Continuous (shape d) := by
  unfold shape
  exact (Real.continuous_rpow_const (by norm_num)).comp
    (continuous_const.add (continuous_const.mul continuous_id))

private theorem shapeDeriv {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    HasDerivAt (shape d) (shapeRate d t) t := by
  have hp : 0 < 1+d*t := by positivity
  have lin : HasDerivAt (fun x : ℝ => 1+d*x) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).const_add 1
  have ex : (2/3:ℝ)-1 = -(1/3) := by norm_num
  unfold shape shapeRate
  simpa only [ex, Function.comp_def] using
    (Real.hasDerivAt_rpow_const (p := (2/3:ℝ)) (Or.inl hp.ne')).comp t lin

private theorem shapeRate_pos {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    0 < shapeRate d t := by
  unfold shapeRate
  positivity

private theorem shape_lt {d x y : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hxy : x < y) :
    shape d x < shape d y := by
  unfold shape
  exact Real.rpow_lt_rpow (by positivity) (by linarith only [mul_lt_mul_of_pos_left hxy hd])
    (by norm_num)

private def slopeRatio (d e t : ℝ) :=
  (e/d)*(((1+d*t)/(1+e*t))^(1/3:ℝ))

private theorem rate_quotient {d e t : ℝ} (hd : 0 < d) (he : 0 < e) (ht : 0 ≤ t) :
    shapeRate e t / shapeRate d t = slopeRatio d e t := by
  have A : 0 < 1+d*t := by positivity
  have B : 0 < 1+e*t := by positivity
  have ap := Real.rpow_pos_of_pos A (1/3:ℝ)
  have bp := Real.rpow_pos_of_pos B (1/3:ℝ)
  unfold shapeRate slopeRatio
  rw [Real.rpow_neg A.le, Real.rpow_neg B.le, Real.div_rpow A.le B.le]
  field_simp [ap.ne', bp.ne', hd.ne']

private theorem slopeRatio_gt {d e x y : ℝ} (hd : 0 < d) (hde : d < e) (hx : 0 ≤ x)
    (hxy : x < y) : slopeRatio d e y < slopeRatio d e x := by
  have he := hd.trans hde
  have hy := hx.trans hxy.le
  have h : (1+d*y)/(1+e*y) < (1+d*x)/(1+e*x) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_pos (sub_pos.mpr hde) (sub_pos.mpr hxy)]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) h (by norm_num)) (by positivity)

private theorem cauchy_slope {d e x y : ℝ} (hd : 0 < d) (he : 0 < e)
    (hx : 0 ≤ x) (hxy : x < y) : ∃ t ∈ Ioo x y,
    (shape e y-shape e x)/(shape d y-shape d x) = slopeRatio d e t := by
  obtain ⟨t, ht, eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (shape d) (shapeRate d)
    hxy (shapeCont d).continuousOn (fun s hs => shapeDeriv hd.le (hx.trans hs.1.le))
    (shape e) (shapeRate e) (shapeCont e).continuousOn
    (fun s hs => shapeDeriv he.le (hx.trans hs.1.le))
  refine ⟨t, ht, ?_⟩
  rw [← rate_quotient hd he (hx.trans ht.1.le)]
  exact (div_eq_div_iff (sub_pos.mpr (shape_lt hd hx hxy)).ne'
    (shapeRate_pos hd (hx.trans ht.1.le)).ne').2 (by simpa only [mul_comm] using eq)

private def basis (d e t : ℝ) : Vec := ![1, shape d t, shape e t]

private theorem basis_det_pos {d e x y z : ℝ} (hd : 0 < d) (hde : d < e)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) :
    0 < (rows (basis d e z) (basis d e y) (basis d e x)).det := by
  have he := hd.trans hde
  have hy := hx.trans hxy.le
  obtain ⟨u, hu, eu⟩ := cauchy_slope hd he hx hxy
  obtain ⟨v, hv, ev⟩ := cauchy_slope hd he hy hyz
  have sc := slopeRatio_gt hd hde (hx.trans hu.1.le) (hu.2.trans hv.1)
  rw [← eu, ← ev] at sc
  have H := (div_lt_div_iff₀ (sub_pos.mpr (shape_lt hd hy hyz))
    (sub_pos.mpr (shape_lt hd hx hxy))).1 sc
  rw [Matrix.det_fin_three]
  change 0 < 1 * shape d y * shape e x - 1 * shape e y * shape d x -
    shape d z * 1 * shape e x + shape d z * shape e y * 1 +
    shape e z * 1 * shape d x - shape e z * shape d y * 1
  nlinarith only [H]

private def sample (d e t : ℝ) : Vec := fun i => weight d e t * basis d e (t^3) i

private theorem sample_weight_pos {d e t : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (ht : 0 ≤ t) :
    0 < weight d e t := by
  unfold weight shape
  positivity

private theorem sample_det_pos {d e x y z : ℝ} (hd : 0 < d) (hde : d < e)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) :
    0 < (rows (sample d e z) (sample d e y) (sample d e x)).det := by
  have he := hd.trans hde
  have hy := hx.trans hxy.le
  have hz := hy.trans hyz.le
  have h : rows (sample d e z) (sample d e y) (sample d e x) =
      Matrix.of (fun i j => (![weight d e z, weight d e y, weight d e x] i) *
        rows (basis d e (z^3)) (basis d e (y^3)) (basis d e (x^3)) i j) := by
    ext i j
    fin_cases i <;> rfl
  rw [h, Matrix.det_mul_column, Fin.prod_univ_three]
  exact mul_pos (mul_pos (mul_pos (sample_weight_pos hd.le he.le hz)
    (sample_weight_pos hd.le he.le hy)) (sample_weight_pos hd.le he.le hx))
    (basis_det_pos hd hde (pow_nonneg hx 3)
      (pow_lt_pow_left₀ hxy hx (by decide)) (pow_lt_pow_left₀ hyz hy (by decide)))

private theorem sample_cont {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    ContinuousOn (sample d e) (Ici 0) := by
  have sh (a : ℝ) : Continuous (fun t : ℝ => shape a (t^3)) :=
    (shapeCont a).comp (continuous_id.pow 3)
  have wt : ContinuousOn (weight d e) (Ici 0) := by
    unfold weight
    refine continuousOn_const.div ((sh d).mul (sh e)).continuousOn ?_
    intro t ht
    have dt : 0 < 1+d*t^3 := by have := mem_Ici.mp ht; positivity
    have et : 0 < 1+e*t^3 := by have := mem_Ici.mp ht; positivity
    exact mul_ne_zero (Real.rpow_pos_of_pos dt _).ne' (Real.rpow_pos_of_pos et _).ne'
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact wt.mul continuousOn_const
  · exact wt.mul (sh d).continuousOn
  · exact wt.mul (sh e).continuousOn

private def detInRow (M : Mat) (i : Fin 3) : Vec →L[ℝ] ℝ :=
  (Matrix.detRowAlternating.toMultilinearMap.toLinearMap M i).toContinuousLinearMap

private theorem detInRow_apply (M : Mat) (i : Fin 3) (v : Vec) :
    detInRow M i v = (M.updateRow i v).det := rfl

private theorem integrate_pos {f : ℝ → Vec} {a b : ℝ}
    (h : a < b) (hi : IntervalIntegrable f volume a b) (M : Mat) (i : Fin 3)
    (hp : ∀ t ∈ Ioo a b, 0 < (M.updateRow i (f t)).det) :
    0 < (M.updateRow i (∫ t in a..b, f t)).det := by
  rw [← detInRow_apply, ← (detInRow M i).intervalIntegral_comp_comm hi]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _
    (fun t ht => by rw [detInRow_apply]; exact hp t ht) h
  exact ⟨(detInRow M i).integrable_comp hi.1, (detInRow M i).integrable_comp hi.2⟩

private theorem replace_first (a b c u : Vec) : (rows a b c).updateRow 0 u = rows u b c := by
  ext i j
  fin_cases i <;> simp [Matrix.updateRow, rows]

private theorem replace_second (a b c u : Vec) : (rows a b c).updateRow 1 u = rows a u c := by
  ext i j
  fin_cases i <;> simp [Matrix.updateRow, rows]

private theorem replace_third (a b c u : Vec) : (rows a b c).updateRow 2 u = rows a b u := by
  ext i j
  fin_cases i <;> simp [Matrix.updateRow, rows]

theorem compact_det_pos {d e x y z : ℝ} (hd : 0 < d) (hde : d < e)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    0 < (compactMatrix d e ![z,y,x]).det := by
  let f := sample d e
  have hi {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) : IntervalIntegrable f volume l u :=
    ((sample_cont hd.le (hd.trans hde).le).mono
      (fun _ hs => hl.trans (mem_Icc.mp hs).1)).intervalIntegrable_of_Icc hlu
  let X := ∫ t in 0..x, f t
  let Y := ∫ t in x..y, f t
  let Z := ∫ t in y..z, f t
  have hthird (v : ℝ) (hv : v ∈ Ioo x y) (w : ℝ) (hw : w ∈ Ioo y z) :
      0 < (rows (f w) (f v) X).det := by
    have h := integrate_pos hx (hi le_rfl hx.le) (rows (f w) (f v) 0) (2:Fin 3)
      (fun u hu => by
        rw [replace_third]
        exact sample_det_pos hd hde hu.1.le (hu.2.trans hv.1) (hv.2.trans hw.1))
    simpa only [replace_third] using h
  have hsecond (w : ℝ) (hw : w ∈ Ioo y z) : 0 < (rows (f w) Y X).det := by
    have h := integrate_pos hxy (hi hx.le hxy.le) (rows (f w) 0 X) (1:Fin 3)
      (fun v hv => by rw [replace_second]; exact hthird v hv w hw)
    simpa only [replace_second] using h
  have hfirst : 0 < (rows Z Y X).det := by
    have h := integrate_pos hyz (hi (hx.trans hxy).le hyz.le) (rows 0 Y X) (0:Fin 3)
      (fun w hw => by rw [replace_first]; exact hsecond w hw)
    simpa only [replace_first] using h
  have ha : (∫ t in 0..y, f t) = X+Y := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hx.le) (hi hx.le hxy.le)
  have hb : (∫ t in 0..z, f t) = X+Y+Z := by
    rw [← ha]
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hi le_rfl (hx.trans hxy).le) (hi (hx.trans hxy).le hyz.le)
  have coeff {u : ℝ} (hu : 0 ≤ u) (j : Fin 3) :
      (∫ t in 0..u, f t) j = ∫ t in 0..u, f t j := by
    exact ((ContinuousLinearMap.proj (R := ℝ) j).intervalIntegral_comp_comm
      (hi le_rfl hu)).symm
  have mat : (compactMatrix d e ![z,y,x]).transpose = rows (X+Y+Z) (X+Y) X := by
    ext i j
    fin_cases i
    · change (∫ t in 0..z, f t j) = (X+Y+Z) j
      rw [← coeff (hx.trans (hxy.trans hyz)).le j, hb]
    · change (∫ t in 0..y, f t j) = (X+Y) j
      rw [← coeff (hx.trans hxy).le j, ha]
    · change (∫ t in 0..x, f t j) = X j
      exact (coeff hx.le j).symm
  have detRow : (rows (X+Y+Z) (X+Y) X).det = (rows Z Y X).det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    change (X+Y+Z) 0 * (X+Y) 1 * X 2 - (X+Y+Z) 0 * (X+Y) 2 * X 1 -
      (X+Y+Z) 1 * (X+Y) 0 * X 2 + (X+Y+Z) 1 * (X+Y) 2 * X 0 +
      (X+Y+Z) 2 * (X+Y) 0 * X 1 - (X+Y+Z) 2 * (X+Y) 1 * X 0 =
      Z 0 * Y 1 * X 2 - Z 0 * Y 2 * X 1 - Z 1 * Y 0 * X 2 +
      Z 1 * Y 2 * X 0 + Z 2 * Y 0 * X 1 - Z 2 * Y 1 * X 0
    simp only [Pi.add_apply]
    ring
  rw [← Matrix.det_transpose, mat, detRow]
  exact hfirst

theorem physicalMatrix_det_pos {A B D c C : ℝ} (hA : 0 < A) (hAB : A < B) (hBD : B < D)
    (hc : 0 < c) (hC : c < C) : 0 < (physicalMatrix A B D c C).det := by
  have h (s : ℝ) (hs : 0 ≤ s) : 0 < s+A := by positivity
  have cp (s : ℝ) (hs : 0 ≤ s) : 0 < cut A s := Real.rpow_pos_of_pos (h s hs) _
  have lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : cut A t < cut A s :=
    Real.rpow_lt_rpow_of_neg (h s hs) (by linarith) (by norm_num)
  rw [physicalMatrix_eq_compact hA hAB.le hBD.le hc.le (hc.trans hC).le]
  exact compact_det_pos (sub_pos.mpr hAB) (sub_lt_sub_right hBD A) (cp C (hc.trans hC).le)
    (lt hc.le hC) (lt le_rfl hc)

end

#print axioms compact_det_pos
#print axioms physicalMatrix_det_pos

end OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantSign
