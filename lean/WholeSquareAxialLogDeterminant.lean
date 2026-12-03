import Mathlib

/-! The zero-winding obstruction for three compactified axial elliptic logs. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialLogDeterminant

open Set MeasureTheory

noncomputable section

def shape (d t : ℝ) : ℝ := (1 + d * t) ^ (2 / 3 : ℝ)

private theorem shape_continuous (d : ℝ) : Continuous (shape d) := by
  unfold shape
  exact (Real.continuous_rpow_const (by norm_num)).comp
    (continuous_const.add (continuous_const.mul continuous_id))

private theorem shape_pos {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) : 0 < shape d t := by
  unfold shape
  exact Real.rpow_pos_of_pos (by positivity) _

private theorem hasDerivAt_shape {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    HasDerivAt (shape d) ((2 / 3 : ℝ) * (1 + d * t) ^ (-(1 / 3) : ℝ) * d) t := by
  have hbase : 0 < 1 + d * t := by positivity
  have hlin : HasDerivAt (fun x : ℝ => 1 + d * x) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).const_add 1
  have hp : (2 / 3 : ℝ) - 1 = -(1 / 3) := by norm_num
  unfold shape
  simpa only [hp, Function.comp_def] using
    (Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hbase.ne')).comp t hlin

def combination (d e a b c t : ℝ) : ℝ := a + b * shape d t + c * shape e t

private theorem combination_continuous (d e a b c : ℝ) :
    Continuous (combination d e a b c) := by
  unfold combination
  exact (continuous_const.add (continuous_const.mul (shape_continuous d))).add
    (continuous_const.mul (shape_continuous e))

private theorem ratio_strict {d e x y : ℝ} (hd : 0 < d) (hde : d < e)
    (hx : 0 ≤ x) (hxy : x < y) : (1 + d * y) / (1 + e * y) < (1 + d * x) / (1 + e * x) := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have he : 0 ≤ e := (hd.trans hde).le
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_pos (sub_pos.mpr hde) (sub_pos.mpr hxy)]

/-- Three distinct nonnegative zeros force all coefficients to vanish. -/
theorem combination_three_zeros {d e a b c x y z : ℝ} (hd : 0 < d) (hde : d < e)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (h₁ : combination d e a b c x = 0) (h₂ : combination d e a b c y = 0)
    (h₃ : combination d e a b c z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have he : 0 < e := hd.trans hde
  let f' (t : ℝ) := b * ((2 / 3 : ℝ) * (1 + d * t) ^ (-(1 / 3) : ℝ) * d) +
    c * ((2 / 3 : ℝ) * (1 + e * t) ^ (-(1 / 3) : ℝ) * e)
  have hf' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (combination d e a b c) (f' t) t := by
    exact (((hasDerivAt_shape hd.le ht).const_mul b).const_add a).add
      ((hasDerivAt_shape he.le ht).const_mul c)
  obtain ⟨u, hu, hfu⟩ := exists_hasDerivAt_eq_zero hxy
    (combination_continuous d e a b c).continuousOn (h₁.trans h₂.symm)
    (fun t ht => hf' t (hx.trans ht.1.le))
  obtain ⟨v, hv, hfv⟩ := exists_hasDerivAt_eq_zero hyz
    (combination_continuous d e a b c).continuousOn (h₂.trans h₃.symm)
    (fun t ht => hf' t (hx.trans (hxy.trans ht.1).le))
  have hu₀ : 0 ≤ u := hx.trans hu.1.le
  have huv : u < v := hu.2.trans hv.1
  have lin (t : ℝ) (ht : 0 ≤ t) (h : f' t = 0) :
      b * d + c * e * (((1 + d * t) / (1 + e * t)) ^ (1 / 3 : ℝ)) = 0 := by
    have hdt : 0 < 1 + d * t := by positivity
    have het : 0 < 1 + e * t := by positivity
    have hd' := Real.rpow_pos_of_pos hdt (1 / 3 : ℝ)
    have he' := Real.rpow_pos_of_pos het (1 / 3 : ℝ)
    dsimp [f'] at h
    rw [Real.rpow_neg hdt.le, Real.rpow_neg het.le] at h
    rw [Real.div_rpow hdt.le het.le]
    field_simp [hd'.ne', he'.ne'] at h ⊢
    nlinarith
  have hstrict : ((1 + d * v) / (1 + e * v)) ^ (1 / 3 : ℝ) <
      ((1 + d * u) / (1 + e * u)) ^ (1 / 3 : ℝ) := by
    have hv₀ := hu₀.trans huv.le
    apply Real.rpow_lt_rpow (by positivity) (ratio_strict hd hde hu₀ huv)
    norm_num
  have hcu := lin u hu₀ hfu
  have hcv := lin v (hu₀.trans huv.le) hfv
  have hzprod : c * (e * (((1 + d * u) / (1 + e * u)) ^ (1 / 3 : ℝ) -
      ((1 + d * v) / (1 + e * v)) ^ (1 / 3 : ℝ))) = 0 := by
    linear_combination hcu - hcv
  have hc : c = 0 := (mul_eq_zero.mp hzprod).resolve_right
    (mul_ne_zero he.ne' (sub_pos.mpr hstrict).ne')
  have hb : b = 0 := (mul_eq_zero.mp (by simpa [hc] using hcu : b * d = 0)).resolve_right hd.ne'
  exact ⟨by simpa [combination, hb, hc] using h₁, hb, hc⟩

private theorem exists_zero_of_integral_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (h : (∫ s in a..b, f s) = 0) :
    ∃ x ∈ Ioo a b, f x = 0 := by
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  by_contra! hn
  by_cases hp : ∀ x ∈ Ioo a b, 0 < f x
  · exact (intervalIntegral.intervalIntegral_pos_of_pos_on hi hp hab).ne' h
  · push Not at hp
    obtain ⟨x, hx, hfx⟩ := hp
    have hfx' := lt_of_le_of_ne hfx (hn x hx)
    have hneg (y : ℝ) (hy : y ∈ Ioo a b) : 0 < -f y := by
      by_contra! hfy
      have hfy' : 0 < f y := lt_of_le_of_ne (by linarith) (Ne.symm (hn y hy))
      rcases le_total x y with hxy | hyx
      · obtain ⟨z, hz, hzf⟩ := intermediate_value_Icc hxy
          (hf.mono (Icc_subset_Icc hx.1.le hy.2.le)) (show (0 : ℝ) ∈ Icc (f x) (f y) from
            ⟨hfx'.le, hfy'.le⟩)
        exact hn z ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩ hzf
      · obtain ⟨z, hz, hzf⟩ := intermediate_value_Icc' hyx
          (hf.mono (Icc_subset_Icc hy.1.le hx.2.le)) (show (0 : ℝ) ∈ Icc (f x) (f y) from
            ⟨hfx'.le, hfy'.le⟩)
        exact hn z ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx.2⟩ hzf
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hi.neg hneg hab
    change 0 < ∫ s in a..b, -f s at hpos
    rw [intervalIntegral.integral_neg, h, neg_zero] at hpos
    exact (lt_irrefl 0) hpos

def weight (d e s : ℝ) : ℝ := 3 / (shape d (s ^ 3) * shape e (s ^ 3))

private theorem weight_pos {d e s : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 ≤ s) :
    0 < weight d e s := by
  unfold weight
  exact div_pos (by norm_num) (mul_pos (shape_pos hd (by positivity)) (shape_pos he (by positivity)))

private theorem weight_continuousOn {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    ContinuousOn (weight d e) (Ici 0) := by
  have hc (q : ℝ) : Continuous (fun s : ℝ => shape q (s ^ 3)) :=
    (shape_continuous q).comp (continuous_id.pow 3)
  unfold weight
  apply continuousOn_const.div ((hc d).mul (hc e)).continuousOn
  intro s hs
  exact mul_ne_zero (shape_pos hd (pow_nonneg hs 3)).ne' (shape_pos he (pow_nonneg hs 3)).ne'

/-- The compactified tail of a linear combination of rows in omitted-index order. -/
def compactTail (d e a b c x : ℝ) : ℝ :=
  ∫ s in 0..x, weight d e s * combination d e a b c (s ^ 3)

/-- No nonzero real coefficient vector annihilates all three compactified tails. -/
theorem compactTail_no_annihilator {d e a b c x y z : ℝ} (hd : 0 < d) (hde : d < e)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (h₁ : compactTail d e a b c x = 0) (h₂ : compactTail d e a b c y = 0)
    (h₃ : compactTail d e a b c z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have he : 0 ≤ e := (hd.trans hde).le
  let f (s : ℝ) := weight d e s * combination d e a b c (s ^ 3)
  have hfc : ContinuousOn f (Ici 0) := (weight_continuousOn hd.le he).mul
    ((combination_continuous d e a b c).comp (continuous_id.pow 3)).continuousOn
  have hf (l u : ℝ) (hl : 0 ≤ l) : ContinuousOn f (Icc l u) :=
    hfc.mono (fun _ hs => hl.trans hs.1)
  have hi (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) : IntervalIntegrable f volume l u :=
    (hf l u hl).intervalIntegrable_of_Icc hlu
  have hxy' : (∫ s in x..y, f s) = 0 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 x le_rfl hx.le) (hi x y hx.le hxy.le)
    change (∫ s in 0..x, f s) = 0 at h₁
    change (∫ s in 0..y, f s) = 0 at h₂
    rw [h₁, h₂, zero_add] at hsplit
    exact hsplit
  have hyz' : (∫ s in y..z, f s) = 0 := by
    have hy : 0 ≤ y := (hx.trans hxy).le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 y le_rfl hy) (hi y z hy hyz.le)
    change (∫ s in 0..y, f s) = 0 at h₂
    change (∫ s in 0..z, f s) = 0 at h₃
    rw [h₂, h₃, zero_add] at hsplit
    exact hsplit
  obtain ⟨u, hu, hfu⟩ := exists_zero_of_integral_zero hx (hf 0 x le_rfl) h₁
  obtain ⟨v, hv, hfv⟩ := exists_zero_of_integral_zero hxy (hf x y hx.le) hxy'
  obtain ⟨w, hw, hfw⟩ := exists_zero_of_integral_zero hyz (hf y z (hx.trans hxy).le) hyz'
  have hv₀ := (hx.trans hv.1).le
  have hw₀ := (hx.trans (hxy.trans hw.1)).le
  have root (s : ℝ) (hs : 0 ≤ s) (hfs : f s = 0) :
      combination d e a b c (s ^ 3) = 0 :=
    (mul_eq_zero.mp hfs).resolve_left (weight_pos hd.le he hs).ne'
  exact combination_three_zeros hd hde (pow_nonneg hu.1.le 3)
    (pow_lt_pow_left₀ (hu.2.trans hv.1) hu.1.le (by decide))
    (pow_lt_pow_left₀ (hv.2.trans hw.1) hv₀ (by decide))
    (root u hu.1.le hfu) (root v hv₀ hfv) (root w hw₀ hfw)


open scoped Matrix

/-- Its columns are indexed by the compact endpoints and its rows by the omitted index. -/
def compactMatrix (d e : ℝ) (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∫ t in 0..s j, weight d e t * (![1, shape d (t ^ 3), shape e (t ^ 3)] i)

private theorem vecMul_compactMatrix {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (s b : Fin 3 → ℝ) (j : Fin 3) (hs : 0 ≤ s j) :
    (b ᵥ* compactMatrix d e s) j = compactTail d e (b 0) (b 1) (b 2) (s j) := by
  let w := weight d e
  let g (t : ℝ) := w t * shape d (t ^ 3)
  let h (t : ℝ) := w t * shape e (t ^ 3)
  have hw : ContinuousOn w (Icc 0 (s j)) :=
    (weight_continuousOn hd he).mono (fun _ ht => ht.1)
  have hg : ContinuousOn g (Icc 0 (s j)) := hw.mul
    ((shape_continuous d).comp (continuous_id.pow 3)).continuousOn
  have hh : ContinuousOn h (Icc 0 (s j)) := hw.mul
    ((shape_continuous e).comp (continuous_id.pow 3)).continuousOn
  have h₀ : IntervalIntegrable (fun t => b 0 * w t) volume 0 (s j) :=
    (hw.const_mul (b 0)).intervalIntegrable_of_Icc hs
  have h₁ : IntervalIntegrable (fun t => b 1 * g t) volume 0 (s j) :=
    (hg.const_mul (b 1)).intervalIntegrable_of_Icc hs
  have h₂ : IntervalIntegrable (fun t => b 2 * h t) volume 0 (s j) :=
    (hh.const_mul (b 2)).intervalIntegrable_of_Icc hs
  rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three]
  change b 0 * (∫ t in 0..s j, w t * 1) + b 1 * (∫ t in 0..s j, g t) +
    b 2 * (∫ t in 0..s j, h t) = _
  simp only [mul_one]
  calc
    _ = ∫ t in 0..s j, b 0 * w t + b 1 * g t + b 2 * h t := by
      rw [intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁]
      simp only [intervalIntegral.integral_const_mul, w, g, h]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [w, g, h, combination]
      ring

/-- The three compactified tails have a trivial kernel on both sides. -/
theorem compactMatrix_det_ne_zero {d e x y z : ℝ} (hd : 0 < d) (hde : d < e)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (compactMatrix d e ![x, y, z]).det ≠ 0 := by
  let s : Fin 3 → ℝ := ![x, y, z]
  intro hdet
  obtain ⟨b, hb, hzero⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have htail (j : Fin 3) (hs : 0 ≤ s j) :
      compactTail d e (b 0) (b 1) (b 2) (s j) = 0 := by
    rw [← vecMul_compactMatrix hd.le (hd.trans hde).le s b j hs, hzero, Pi.zero_apply]
  obtain ⟨h₀, h₁, h₂⟩ := compactTail_no_annihilator hd hde hx hxy hyz
    (htail 0 hx.le) (htail 1 (hx.trans hxy).le) (htail 2 (hx.trans (hxy.trans hyz)).le)
  apply hb
  funext i
  fin_cases i <;> assumption

end

#print axioms combination_three_zeros
#print axioms compactTail_no_annihilator
#print axioms compactMatrix_det_ne_zero

end OMA.SemiMagicCubes.WholeSquareAxialLogDeterminant
