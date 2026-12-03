import WholeSquareAxialLogDeterminantTransfer

/-! A concrete transverse two-gap half-mass example. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantExample

open Set MeasureTheory WholeSquareAxialLogDeterminantTransfer

noncomputable section

def delta : ℝ := 1/1000

private abbrev unitInterval := Icc (0:ℝ) 1

private theorem delta_pos : 0 < delta := by norm_num [delta]

private theorem density_cont (d : ℝ) (hd : 0 ≤ d) :
    ContinuousOn (halfDensity d) unitInterval := by
  have H : Continuous (fun t : ℝ => 1+d*t^3) := by fun_prop
  unfold halfDensity
  exact H.continuousOn.rpow_const (fun t ht =>
    Or.inl (show 0 < 1+d*t^3 by have := (mem_Icc.mp ht).1; positivity).ne')

private theorem integral_of_bounds {f : ℝ → ℝ} {a b k : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (h : ∀ t ∈ unitInterval, |f t| ≤ k) :
    |∫ t in a..b, f t| ≤ k*(b-a) := by
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b)
    (fun t ht => by
      rw [uIoc_of_le hab] at ht
      simpa only [Real.norm_eq_abs] using h t ⟨ha.trans ht.1.le, ht.2.trans hb⟩)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using H

/-- An interval integral with half of its total probability mass subtracted. -/
def residual (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (∫ t in x..y, f t) - (∫ t in 0..1, f t)/2

private theorem residual_sub {f g : ℝ → ℝ}
    (hf : ContinuousOn f unitInterval) (hg : ContinuousOn g unitInterval)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    residual (fun t => f t-g t) x y = residual f x y - residual g x y := by
  have subs : Icc x y ⊆ unitInterval := Icc_subset_Icc hx hy
  have fi : IntervalIntegrable f volume x y :=
    (hf.mono subs).intervalIntegrable_of_Icc hxy
  have gi : IntervalIntegrable g volume x y :=
    (hg.mono subs).intervalIntegrable_of_Icc hxy
  have fi' : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable_of_Icc (by norm_num)
  have gi' : IntervalIntegrable g volume 0 1 :=
    hg.intervalIntegrable_of_Icc (by norm_num)
  unfold residual
  rw [intervalIntegral.integral_sub fi gi, intervalIntegral.integral_sub fi' gi']
  ring

private theorem residual_smul (q : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    residual (fun t => q*f t) x y = q*residual f x y := by
  unfold residual
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private theorem residual_abs {f : ℝ → ℝ} {x y k : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hk : 0 ≤ k)
    (h : ∀ t ∈ unitInterval, |f t| ≤ k) :
    |residual f x y| ≤ (3/2)*k := by
  have L := integral_of_bounds hx hxy hy h
  have R := integral_of_bounds (a := (0:ℝ)) (b := 1) le_rfl (by norm_num) le_rfl h
  simp only [sub_zero, mul_one] at R
  have room : k*(y-x) ≤ k*1 := mul_le_mul_of_nonneg_left (by linarith) hk
  unfold residual
  calc
    _ ≤ |∫ t in x..y, f t| + |(∫ t in 0..1, f t)/2| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (∫ t in x..y, f t) (-((∫ t in 0..1, f t)/2))
    _ ≤ (3/2)*k := by rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith

private theorem rpow_neg_error {p z : ℝ} (hp : p ≤ 0) (hz : 1 ≤ z) :
    |z^p-1| ≤ (-p)*(z-1) := by
  rcases eq_or_lt_of_le hz with rfl | hz
  · simp
  have fcont : ContinuousOn (fun t : ℝ => t^p) (Icc 1 z) := by
    exact continuousOn_id.rpow_const (fun t ht => Or.inl
      (show 0 < t from (by norm_num : (0:ℝ) < 1).trans_le ht.1).ne')
  obtain ⟨q, hq, hv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^p)
    (fun t => p*t^(p-1)) hz fcont
    (fun t ht => Real.hasDerivAt_rpow_const
      (Or.inl (show 0 < t from (by norm_num : (0:ℝ)<1).trans ht.1).ne'))
  rw [Real.one_rpow, eq_div_iff (sub_ne_zero.mpr hz.ne')] at hv
  rw [← hv, abs_mul, abs_mul, abs_of_nonpos hp,
    abs_of_nonneg (Real.rpow_nonneg (by linarith [hq.1]) _), abs_of_pos (sub_pos.mpr hz)]
  have qbound : q^(p-1) ≤ 1 := by
    simpa only [Real.one_rpow] using
      (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1) hq.1.le (by linarith : p-1≤0))
  exact mul_le_mul_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left qbound (neg_nonneg.mpr hp))
    (sub_nonneg.mpr hz.le)

private theorem density_error {t : ℝ} (ht : t ∈ unitInterval) :
    |halfDensity delta t-1| ≤ (2/3)*delta := by
  have H : 0 ≤ delta*t^3 := mul_nonneg delta_pos.le (pow_nonneg ht.1 _)
  have T : t^3 ≤ (1:ℝ)^3 := pow_le_pow_left₀ ht.1 ht.2 3
  unfold halfDensity
  exact (rpow_neg_error (by norm_num : (-(2/3):ℝ)≤0) (by linarith : 1≤1+delta*t^3)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left T delta_pos.le])

private def secant (t : ℝ) : ℝ := (halfDensity (2*delta) t-halfDensity delta t)/delta
private def moment (t : ℝ) : ℝ := -(2/3:ℝ)*t^3

private theorem secant_error {t : ℝ} (ht : t ∈ unitInterval) :
    |secant t-moment t| ≤ (20/9)*delta := by
  have hd : delta < 2*delta := by linarith [delta_pos]
  have cont : ContinuousOn (fun d => halfDensity d t) (Icc delta (2*delta)) := by
    have H : Continuous (fun d : ℝ => 1+d*t^3) := by fun_prop
    unfold halfDensity
    exact H.continuousOn.rpow_const (fun d hd' => Or.inl
      (show 0 < 1+d*t^3 by have := delta_pos.le.trans hd'.1; have := ht.1; positivity).ne')
  have deriv (d : ℝ) (h : d ∈ Ioo delta (2*delta)) :
      HasDerivAt (fun d => halfDensity d t) ((-(2/3):ℝ)*(1+d*t^3)^(-(5/3):ℝ)*t^3) d := by
    have z : 0 < 1+d*t^3 := by have := delta_pos.le.trans h.1.le; have := ht.1; positivity
    have lin : HasDerivAt (fun d : ℝ => 1+d*t^3) (t^3) d := by
      simpa only [one_mul, id_eq] using ((hasDerivAt_id d).mul_const (t^3)).const_add 1
    have ex : (-(2/3):ℝ)-1= -(5/3) := by norm_num
    unfold halfDensity
    simpa only [ex, Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := (-(2/3):ℝ)) (Or.inl z.ne')).comp d lin
  obtain ⟨q, hq, eq⟩ := exists_hasDerivAt_eq_slope _ _ hd cont deriv
  rw [show 2*delta-delta=delta by ring] at eq
  have q0 : 0 ≤ q := delta_pos.le.trans hq.1.le
  have t3 : t^3 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 3
  have z : 1 ≤ 1+q*t^3 := by linarith only [mul_nonneg q0 (pow_nonneg ht.1 3)]
  have e := rpow_neg_error (show (-(5/3):ℝ)≤0 by norm_num) z
  have e' : |(1+q*t^3)^(-(5/3):ℝ)-1| ≤ (10/3)*delta := by
    apply e.trans
    have qcap : q*t^3 ≤ 2*delta :=
      (by simpa using mul_le_mul_of_nonneg_left t3 q0 : q*t^3 ≤ q).trans hq.2.le
    linarith only [qcap]
  unfold secant moment
  rw [← eq, show (-(2/3):ℝ)*(1+q*t^3)^(-(5/3):ℝ)*t^3 - -(2/3)*t^3 =
      (-(2/3))*t^3*((1+q*t^3)^(-(5/3):ℝ)-1) by ring, abs_mul, abs_mul,
    abs_of_nonpos (by norm_num : (-(2/3):ℝ)≤0),
    abs_of_nonneg (pow_nonneg ht.1 3)]
  calc
    _ ≤ (2/3 : ℝ)*1*((10/3)*delta) := by
      apply mul_le_mul _ e' (abs_nonneg _) (by norm_num)
      norm_num
      linarith only [t3]
    _ = _ := by ring

private theorem first_error {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    |residual (halfDensity delta) x y-(y-x-1/2)| ≤ delta := by
  have e := residual_abs hx hxy hy (by linarith [delta_pos] : (0:ℝ)≤(2/3)*delta)
    (fun t ht => density_error ht)
  rw [residual_sub (density_cont delta delta_pos.le) continuousOn_const hx hxy hy] at e
  have H : residual (fun _ => (1:ℝ)) x y = y-x-1/2 := by
    simp [residual, intervalIntegral.integral_const, smul_eq_mul]
  rw [H] at e
  linarith only [e]

private theorem second_error {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    |residual secant x y-residual moment x y| ≤ (10/3)*delta := by
  have hc : ContinuousOn secant unitInterval := by
    unfold secant
    exact ((density_cont _ (by linarith [delta_pos])).sub
      (density_cont _ delta_pos.le)).div_const _
  have hm : Continuous moment := by unfold moment; fun_prop
  have e := residual_abs hx hxy hy (by linarith [delta_pos] : (0:ℝ)≤(20/9)*delta)
    (fun t ht => secant_error ht)
  rw [residual_sub hc hm.continuousOn hx hxy hy] at e
  linarith only [e]

def mass (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in 0..x, f t

private theorem mass_cont {f : ℝ → ℝ} (h : ContinuousOn f unitInterval) :
    ContinuousOn (mass f) unitInterval := by
  have H := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
    (b₁ := 0) (b₂ := 1) (a := 0)
    (h.intervalIntegrable_of_Icc (by norm_num)) left_mem_uIcc
  change ContinuousOn (fun b : ℝ => ∫ t in 0..b, f t) (Icc 0 1)
  simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using H

private theorem mass_sub {f : ℝ → ℝ} (h : ContinuousOn f unitInterval)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    mass f y - mass f x = ∫ t in x..y, f t := by
  have H := intervalIntegral.integral_add_adjacent_intervals
    ((h.mono (Icc_subset_Icc le_rfl (hxy.trans hy))).intervalIntegrable_of_Icc hx (μ:=volume))
    ((h.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy (μ:=volume))
  unfold mass
  linarith only [H]

private theorem residual_as_mass {f : ℝ → ℝ} (h : ContinuousOn f unitInterval)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    residual f x y = mass f y - mass f x - mass f 1 / 2 := by
  unfold residual
  rw [← mass_sub h hx hxy hy]
  rfl

private theorem mass_lipschitz {f : ℝ → ℝ} (h : ContinuousOn f unitInterval)
    {x y K : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval)
    (bound : ∀ s ∈ unitInterval, |f s| ≤ K) :
    |mass f y-mass f x| ≤ K*|y-x| := by
  rcases le_total x y with hxy | hyx
  · rw [mass_sub h hx.1 hxy hy.2, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact integral_of_bounds hx.1 hxy hy.2 bound
  · rw [abs_sub_comm (mass f y), abs_sub_comm y, mass_sub h hy.1 hyx hx.2,
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact integral_of_bounds hy.1 hyx hx.2 bound

private def interval := Icc (1/4:ℝ) (7/16)
private def f := halfDensity delta

private theorem on_unit {x : ℝ} (hx : x ∈ interval) : x ∈ unitInterval :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem fcont : ContinuousOn f unitInterval := density_cont _ delta_pos.le

private theorem find_upper (x : ℝ) (hx : x ∈ interval) :
    ∃ y ∈ Ioo x 1, residual f x y = 0 := by
  have xu := on_unit hx
  have rcont : ContinuousOn (residual f x) (Icc x 1) := by
    refine ((mass_cont fcont).mono (Icc_subset_Icc xu.1 le_rfl) |>.sub
      (continuousOn_const (c := mass f x)) |>.sub
      (continuousOn_const (c := mass f 1 / 2))).congr ?_
    intro t ht
    exact residual_as_mass fcont xu.1 ht.1 ht.2
  have hl : residual f x x < 0 := by
    have H := (abs_le.mp (first_error xu.1 le_rfl xu.2)).2
    norm_num [f,delta] at H ⊢
    linarith
  have hr : 0 < residual f x 1 := by
    have H := (abs_le.mp (first_error xu.1 xu.2 le_rfl)).1
    norm_num [f,delta] at H ⊢
    linarith [hx.2]
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc xu.2 rcont
    (show (0:ℝ) ∈ Icc (residual f x x) (residual f x 1) from ⟨hl.le, hr.le⟩)
  refine ⟨y, ⟨?_, ?_⟩, hy0⟩
  · exact lt_of_le_of_ne hy.1 (fun e => hl.ne (by simpa [e] using hy0))
  · exact lt_of_le_of_ne hy.2 (fun e => hr.ne' (by simpa [e] using hy0))

private theorem mass_slope_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b-a)/2 ≤ mass f b - mass f a := by
  rw [mass_sub fcont ha hab hb]
  have hi := (fcont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab (μ:=volume)
  have H := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
    (fun t ht => by
      have := (abs_le.mp (density_error (show t ∈ unitInterval from
        ⟨ha.trans ht.1, ht.2.trans hb⟩))).1
      unfold f
      norm_num [delta] at this ⊢
      linarith : ∀ t ∈ Icc a b, (1/2:ℝ) ≤ f t)
  rw [intervalIntegral.integral_const] at H
  simpa only [smul_eq_mul, div_eq_mul_inv, one_mul] using H

private theorem moment_cont : Continuous moment := by unfold moment; fun_prop

private theorem moment_residual (x y : ℝ) :
    residual moment x y = -(2/3:ℝ)*((y^4-x^4)/4-1/8) := by
  unfold moment residual
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

private theorem target_error {x y : ℝ} (hx : x ∈ interval)
    (hy : y ∈ Ioo x 1) (hy0 : residual f x y = 0) :
    |residual secant x y-residual moment x (x+1/2)| ≤ 4*delta := by
  have xu := on_unit hx
  have yu : y ∈ unitInterval := ⟨xu.1.trans hy.1.le, hy.2.le⟩
  have zu : x+1/2 ∈ unitInterval := ⟨by linarith [xu.1], by linarith [hx.2]⟩
  have close : |y-(x+1/2)| ≤ delta := by
    have E := first_error xu.1 hy.1.le hy.2.le
    change residual (halfDensity delta) x y = 0 at hy0
    rw [hy0, zero_sub, abs_neg, show y-x-1/2 = y-(x+1/2) by ring] at E
    exact E
  have ml := mass_lipschitz moment_cont.continuousOn zu yu
    (K := (2/3:ℝ)) (fun t ht => by
      unfold moment
      rw [abs_mul, abs_of_nonpos (by norm_num : (-(2/3):ℝ) ≤ 0),
        abs_of_nonneg (pow_nonneg ht.1 _)]
      have := pow_le_pow_left₀ ht.1 ht.2 3
      linarith only [this])
  have md : |residual moment x y-residual moment x (x+1/2)| ≤ (2/3)*delta := by
    rw [residual_as_mass moment_cont.continuousOn xu.1 hy.1.le yu.2,
      residual_as_mass moment_cont.continuousOn xu.1 (by linarith) zu.2,
      show mass moment y - mass moment x - mass moment 1 / 2 -
        (mass moment (x+1/2) - mass moment x - mass moment 1 / 2) =
        mass moment y - mass moment (x+1/2) by ring]
    exact ml.trans (mul_le_mul_of_nonneg_left close (by norm_num))
  calc
    _ ≤ |residual secant x y-residual moment x y| +
        |residual moment x y-residual moment x (x+1/2)| := by
      exact abs_sub_le _ _ _
    _ ≤ _ := by linarith only [second_error xu.1 hy.1.le hy.2.le, md]

/-- At the explicit gap sizes, one ordered middle interval has half the mass for both densities. -/
theorem exists_transverse_half_mass :
    ∃ x y : ℝ, x ∈ Icc (1/4:ℝ) (7/16) ∧ y ∈ Ioo x 1 ∧ |y-x-1/2| ≤ delta ∧
      residual (halfDensity delta) x y = 0 ∧ residual (halfDensity (2*delta)) x y = 0 ∧
      0 < halfDensity delta y * halfDensity (2*delta) x -
          halfDensity delta x * halfDensity (2*delta) y := by
  classical
  have F (x : ℝ) : ∃ y, x ∈ interval → y ∈ Ioo x 1 ∧ residual f x y = 0 := by
    by_cases h : x ∈ interval
    · obtain ⟨y, hy, h0⟩ := find_upper x h
      exact ⟨y, fun _ => ⟨hy,h0⟩⟩
    · exact ⟨0, fun hx => (h hx).elim⟩
  choose y hy using F
  have yu (x : ℝ) (hx : x ∈ interval) : y x ∈ unitInterval :=
    ⟨(on_unit hx).1.trans (hy x hx).1.1.le, (hy x hx).1.2.le⟩
  have eq (x : ℝ) (hx : x ∈ interval) : mass f (y x) = mass f x + mass f 1 / 2 := by
    have e := (hy x hx).2
    rw [residual_as_mass fcont (on_unit hx).1 (hy x hx).1.1.le (yu x hx).2] at e
    linarith only [e]
  have absF (t s : ℝ) (ht : t ∈ interval) (hs : s ∈ interval) :
      |mass f t-mass f s| ≤ 2*|t-s| := by
    refine mass_lipschitz fcont (on_unit hs) (on_unit ht) (fun u hu => ?_)
    have e := density_error hu
    unfold f
    norm_num [delta] at e ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp e).1], by linarith [(abs_le.mp e).2]⟩
  have inverse_bound {s t : ℝ} (hs : s ∈ interval) (ht : t ∈ interval) :
      |y t-y s| ≤ 4*|t-s| := by
    have comparison : |mass f (y t)-mass f (y s)| ≤ 2*|t-s| := by
      rw [eq t ht, eq s hs, add_sub_add_right_eq_sub]
      exact absF t s ht hs
    rcases le_total (y s) (y t) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] 
      have H := mass_slope_lower (yu s hs).1 h (yu t ht).2
      have hc := (le_abs_self _).trans comparison
      linarith only [H, hc]
    · rw [abs_sub_comm (y t), abs_of_nonneg (sub_nonneg.mpr h)]
      have H := mass_slope_lower (yu t ht).1 h (yu s hs).2
      rw [abs_sub_comm (mass f (y t))] at comparison
      have hc := (le_abs_self _).trans comparison
      linarith only [H, hc]
  have ycont : ContinuousOn y interval := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 4) (fun s hs t ht => ?_)).continuousOn
    rw [dist_comm (y s), dist_comm s, Real.dist_eq, Real.dist_eq]
    exact inverse_bound hs ht
  have scont : ContinuousOn secant unitInterval := by
    unfold secant
    exact ((density_cont _ (by linarith [delta_pos])).sub fcont).div_const _
  have gcont : ContinuousOn (fun x => residual secant x (y x)) interval := by
    apply (((mass_cont scont).comp ycont yu).sub
      ((mass_cont scont).mono (fun _ hx => on_unit hx)) |>.sub
      (continuousOn_const (c := mass secant 1 / 2))).congr
    intro x hx
    exact residual_as_mass scont (on_unit hx).1 (hy x hx).1.1.le (yu x hx).2
  have lo : 0 < residual secant (1/4) (y (1/4)) := by
    have h : (1/4:ℝ) ∈ interval := by norm_num [interval]
    have H := (abs_le.mp (target_error h (hy _ h).1 (hy _ h).2)).1
    rw [moment_residual] at H
    norm_num [delta] at H
    linarith
  have hi : residual secant (7/16) (y (7/16)) < 0 := by
    have h : (7/16:ℝ) ∈ interval := by norm_num [interval]
    have H := (abs_le.mp (target_error h (hy _ h).1 (hy _ h).2)).2
    rw [moment_residual] at H
    norm_num [delta] at H
    linarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by norm_num : (1/4:ℝ) ≤ 7/16) gcont
    (show (0:ℝ) ∈ Icc (residual secant (7/16) (y (7/16)))
      (residual secant (1/4) (y (1/4))) from ⟨hi.le, lo.le⟩)
  have yopen := (hy x hx).1
  have e := first_error (on_unit hx).1 yopen.1.le yopen.2.le
  have e0 := (hy x hx).2
  change residual (halfDensity delta) x (y x) = 0 at e0
  rw [e0, zero_sub, abs_neg] at e
  have e2 : residual (halfDensity (2*delta)) x (y x) = 0 := by
    change residual secant x (y x) = 0 at hx0
    have HS : secant = fun t => delta⁻¹*(halfDensity (2*delta) t-halfDensity delta t) := by
      funext t
      simp only [secant, div_eq_mul_inv, mul_comm]
    rw [HS, residual_smul, residual_sub (density_cont (2*delta) (by linarith [delta_pos]))
      (density_cont delta delta_pos.le) (on_unit hx).1 yopen.1.le yopen.2.le, e0, sub_zero] at hx0
    exact (mul_eq_zero.mp hx0).resolve_left (inv_ne_zero delta_pos.ne')
  exact ⟨x, y x, hx, yopen, e, e0, e2,
    half_mass_transverse delta_pos.le (by linarith [delta_pos]) (on_unit hx).1 yopen.1⟩

#print axioms exists_transverse_half_mass

end
end OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantExample
