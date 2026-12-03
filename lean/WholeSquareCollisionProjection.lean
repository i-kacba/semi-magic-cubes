import Mathlib

/-! Exact secant identities for the two-gap curve in
WholeSquareCollisionProjection.md. Smoothness, projective intersections and
monodromy are geometric inputs in the note. -/

namespace OMA.SemiMagicCubes.WholeSquareCollisionProjection

def weight (a d : ℝ) : ℝ := (2 * a + d) * d ^ 2

def gap (a d : ℝ) : ℝ := (a + d) ^ 3 - a ^ 3

theorem step_decreases {a b d e : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (he : 0 < e) (h : gap a d = gap b e) : e < d := by
  by_contra hn
  have hde : d ≤ e := le_of_not_gt hn
  have hb : 0 < b := ha.trans hab
  have h₁ : 3 * a ^ 2 + 3 * a * d + d ^ 2 <
      3 * b ^ 2 + 3 * b * d + d ^ 2 := by
    have := mul_pos (sub_pos.mpr hab) (show 0 < 3 * (a + b + d) by linarith)
    nlinarith
  have h₂ : 3 * b ^ 2 + 3 * b * d + d ^ 2 ≤
      3 * b ^ 2 + 3 * b * e + e ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr hde) (show 0 ≤ 3 * b + d + e by linarith)
    nlinarith
  have h₃ := mul_lt_mul_of_pos_left (h₁.trans_le h₂) hd
  have h₄ := mul_le_mul_of_nonneg_right hde
    (show 0 ≤ 3 * b ^ 2 + 3 * b * e + e ^ 2 by positivity)
  have := h₃.trans_le h₄
  unfold gap at h
  nlinarith only [this, h]

theorem cube_step_lt_gap {a d H : ℝ} (ha : 0 < a) (hd : 0 < d)
    (h : gap a d = H) : d ^ 3 < H := by
  have hp := mul_pos (mul_pos ha hd) (show 0 < 3 * (a + d) by positivity)
  unfold gap at h
  nlinarith only [hp, h]

theorem weight_conic {a d H : ℝ} (h : gap a d = H) :
    3 * weight a d ^ 2 = 4 * H * d ^ 3 - (d ^ 3) ^ 2 := by
  unfold gap at h
  unfold weight
  linear_combination 4 * d ^ 3 * h

theorem chord_factor {a b d e H t : ℝ}
    (h₀ : gap a d = H) (h₁ : gap b e = H) :
    ((b + t * e) ^ 3 - (a + t * d) ^ 3) - (b ^ 3 - a ^ 3) =
      (t * (t - 1) / 2) *
        (3 * (weight b e - weight a d) + (2 * t - 1) * (e ^ 3 - d ^ 3)) := by
  unfold gap at h₀ h₁
  unfold weight
  linear_combination t * (h₁ - h₀)

theorem weight_increases {H D E W V : ℝ}
    (hE : 0 < E) (hED : E < D) (hDH : D < H) (hW : 0 < W) (hV : 0 < V)
    (h₀ : 3 * W ^ 2 = 4 * H * D - D ^ 2) (h₁ : 3 * V ^ 2 = 4 * H * E - E ^ 2) :
    V < W := by
  have hp := mul_pos (sub_pos.mpr hED) (show 0 < 4 * H - D - E by linarith)
  have hsq : V ^ 2 < W ^ 2 := by nlinarith only [hp, h₀, h₁]
  exact (sq_lt_sq₀ hV.le hW.le).mp hsq

theorem secant_equation {H D E W V t : ℝ} (hne : D ≠ E)
    (h₀ : 3 * W ^ 2 = 4 * H * D - D ^ 2) (h₁ : 3 * V ^ 2 = 4 * H * E - E ^ 2)
    (ht : 3 * (W - V) + (2 * t - 1) * (D - E) = 0) :
    (1 - 2 * t) * (W + V) = 4 * H - D - E := by
  have hmul :
      (D - E) * ((1 - 2 * t) * (W + V) - (4 * H - D - E)) = 0 := by
    linear_combination h₀ - h₁ - (W + V) * ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne))

theorem different_secants {H D E F W V U t : ℝ}
    (hF : 0 < F) (hFE : F < E) (hED : E < D) (hDH : D < H)
    (hW : 0 < W) (hV : 0 < V) (hU : 0 < U)
    (hV₀ : 3 * V ^ 2 = 4 * H * E - E ^ 2) (hU₀ : 3 * U ^ 2 = 4 * H * F - F ^ 2)
    (h₁ : (1 - 2 * t) * (W + V) = 4 * H - D - E)
    (h₂ : (1 - 2 * t) * (W + U) = 4 * H - D - F) : False := by
  have hUV := weight_increases hF hFE (hED.trans hDH) hV hU hV₀ hU₀
  have hpos : 0 < 1 - 2 * t := by
    have hp : 0 < (1 - 2 * t) * (W + V) := by rw [h₁]; linarith
    exact pos_of_mul_pos_left hp (by positivity)
  have := mul_lt_mul_of_pos_left (show W + U < W + V by linarith) hpos
  rw [h₁, h₂] at this
  linarith

theorem no_third_on_chord {a b c d e f H t : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h₀ : gap a d = H) (h₁ : gap b e = H) (h₂ : gap c f = H)
    (ht₁ : (b + t * e) ^ 3 - (a + t * d) ^ 3 = b ^ 3 - a ^ 3)
    (ht₂ : (c + t * f) ^ 3 - (a + t * d) ^ 3 = c ^ 3 - a ^ 3) :
    t = 0 ∨ t = 1 := by
  by_contra hn
  push Not at hn
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hcancel : t * (t - 1) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hn.1 (sub_ne_zero.mpr hn.2)) (by norm_num)
  have de := (Odd.strictMono_pow (by decide : Odd (3 : ℕ)))
    (step_decreases ha hab hd he (h₀.trans h₁.symm))
  have ef := (Odd.strictMono_pow (by decide : Odd (3 : ℕ)))
    (step_decreases (ha.trans hab) hbc he hf (h₁.trans h₂.symm))
  have strip (x y : ℝ) (hx : gap x y = H)
      (hx' : (x + t * y) ^ 3 - (a + t * d) ^ 3 = x ^ 3 - a ^ 3)
      (hy : y ^ 3 < d ^ 3) :
      (1 - 2 * t) * (weight a d + weight x y) = 4 * H - d ^ 3 - y ^ 3 := by
    have h := chord_factor (t := t) h₀ hx
    rw [hx', sub_self, eq_comm, mul_eq_zero] at h
    have hpol := h.resolve_left hcancel
    apply secant_equation hy.ne.symm (weight_conic h₀) (weight_conic hx)
    linarith
  exact different_secants (by positivity : 0 < f ^ 3) ef de (cube_step_lt_gap ha hd h₀)
    (by unfold weight; positivity)
    (by unfold weight; positivity)
    (by unfold weight; positivity)
    (weight_conic h₁) (weight_conic h₂) (strip b e h₁ ht₁ de)
    (strip c f h₂ ht₂ (ef.trans de))

/-- The nonendpoint root of a single cubic has a strictly negative first
coordinate in the affine chart of the original marks. -/
theorem one_cubic_wrong_sign {a b d e H t : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (he : 0 < e)
    (h₀ : gap a d = H) (h₁ : gap b e = H)
    (ht : 3 * (weight a d - weight b e) + (2 * t - 1) * (d ^ 3 - e ^ 3) = 0) :
    a + t * d < 0 := by
  let D := d ^ 3
  let E := e ^ 3
  let W := weight a d
  let V := weight b e
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hED : E < D := (Odd.strictMono_pow (by decide : Odd (3 : ℕ)))
    (step_decreases ha hab hd he (h₀.trans h₁.symm))
  have hH : D < H := cube_step_lt_gap ha hd h₀
  have hW : 0 < W := by dsimp [W, weight]; positivity
  have hb : 0 < b := ha.trans hab
  have hV : 0 < V := by dsimp [V, weight]; positivity
  have hc : 3 * W ^ 2 = 4 * H * D - D ^ 2 := weight_conic h₀
  have hd' : 3 * V ^ 2 = 4 * H * E - E ^ 2 := weight_conic h₁
  have hVW := weight_increases hE hED hH hW hV hc hd'
  have hs := secant_equation hED.ne.symm hc hd' ht
  have htpos : 0 < 1 - 2 * t := by
    have hp : 0 < (1 - 2 * t) * (W + V) := by rw [hs]; linarith
    exact pos_of_mul_pos_left hp (by positivity)
  have hmul := mul_lt_mul_of_pos_left hVW htpos
  have hbound : 2 * H - D < (1 - 2 * t) * W := by
    linarith [hs, hmul, hED]
  have hsq : W ^ 2 < (2 * H - D) * D := by
    have hp := mul_pos (sub_pos.mpr hH) hD
    nlinarith only [hp, hc]
  have hbound' := hsq.trans (mul_lt_mul_of_pos_right hbound hD)
  have hdiff : 0 < W * ((1 - 2 * t) * D - W) := by nlinarith only [hbound']
  have hl := pos_of_mul_pos_right hdiff hW.le
  have hfinal : 0 < d ^ 2 * (-2 * (a + t * d)) := by
    dsimp [D, W, weight] at hl
    nlinarith only [hl]
  have := pos_of_mul_pos_right hfinal (sq_nonneg d)
  linarith

/-- Scalar cancellation for the double layer in the dual discriminant.
    The hypotheses describe a simple tangent transposition. -/
theorem residual_transposition (i j k a b : Fin 9)
    (fixed : ∀ x ∈ ({i,j,k} : Finset (Fin 9)), Equiv.swap a b x = x)
    (hne : a ≠ b) : a ∉ ({i,j,k} : Finset (Fin 9)) ∧ b ∉ ({i,j,k} : Finset (Fin 9)) := by
  constructor
  · intro hm
    simpa [hne.symm] using fixed a hm
  · intro hm
    simpa [hne] using fixed b hm

private theorem rolle_positive (F F' : ℝ → ℝ)
    (hderiv : ∀ x > 0, HasDerivAt F (F' x) x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (heq : F a = F b) :
    ∃ x, a < x ∧ x < b ∧ F' x = 0 := by
  obtain ⟨x, hx, hz⟩ := exists_hasDerivAt_eq_zero hab
    (fun z hz ↦ (hderiv z (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
    heq (fun z hz ↦ hderiv z (ha.trans hz.1))
  exact ⟨x, hx.1, hx.2, hz⟩

/-- Two applications of Rolle reduce four plane intersections to a
collision in a strictly increasing derivative ratio. -/
theorem four_zeros_force_zero_coefficients
    (F p u v q R : ℝ → ℝ) (A B C : ℝ)
    (hp : ∀ x > 0, 0 < p x) (hq : ∀ x > 0, 0 < q x)
    (hm : StrictMonoOn R (Set.Ioi 0))
    (hF : ∀ x > 0, HasDerivAt F (p x * (A + B * u x + C * v x)) x)
    (hu : ∀ x > 0, HasDerivAt u (q x) x)
    (hv : ∀ x > 0, HasDerivAt v (q x * R x) x)
    {x₀ x₁ x₂ x₃ : ℝ} (hx₀ : 0 < x₀) (h01 : x₀ < x₁) (h12 : x₁ < x₂)
    (h23 : x₂ < x₃) (hz₀ : F x₀ = 0) (hz₁ : F x₁ = 0) (hz₂ : F x₂ = 0)
    (hz₃ : F x₃ = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  obtain ⟨y₀, hy₀, hy₁, hf₀⟩ := rolle_positive F _ hF hx₀ h01 (hz₀.trans hz₁.symm)
  obtain ⟨y₁, hy₂, hy₃, hf₁⟩ :=
    rolle_positive F _ hF (hx₀.trans h01) h12 (hz₁.trans hz₂.symm)
  obtain ⟨y₂, hy₄, _, hf₂⟩ :=
    rolle_positive F _ hF ((hx₀.trans h01).trans h12) h23 (hz₂.trans hz₃.symm)
  let G x := A + B * u x + C * v x
  have hG (x : ℝ) (hx : 0 < x) : HasDerivAt G (q x * (B + C * R x)) x := by
    have hd := (((hu x hx).const_mul B).const_add A).add ((hv x hx).const_mul C)
    rw [show B * q x + C * (q x * R x) = q x * (B + C * R x) by ring] at hd
    exact hd
  have hzero (y : ℝ) (hy : 0 < y)
      (hz : p y * (A + B * u y + C * v y) = 0) : G y = 0 :=
    (mul_eq_zero.mp hz).resolve_left (hp y hy).ne'
  have hy₀p := hx₀.trans hy₀
  have h01' := hy₁.trans hy₂
  have hy₁p := hy₀p.trans h01'
  have h12' := hy₃.trans hy₄
  have g₀ := hzero y₀ hy₀p hf₀
  have g₁ := hzero y₁ hy₁p hf₁
  have g₂ := hzero y₂ (hy₁p.trans h12') hf₂
  obtain ⟨z₀, hz₀', hz₁', hg₀⟩ := rolle_positive G _ hG hy₀p h01' (g₀.trans g₁.symm)
  obtain ⟨z₁, hz₂', _, hg₁⟩ := rolle_positive G _ hG hy₁p h12' (g₁.trans g₂.symm)
  have hz0p := hy₀p.trans hz₀'
  have hz1p := hy₁p.trans hz₂'
  have hr := hm hz0p hz1p (hz₁'.trans hz₂')
  have hb₀ := (mul_eq_zero.mp hg₀).resolve_left (hq z₀ hz0p).ne'
  have hb₁ := (mul_eq_zero.mp hg₁).resolve_left (hq z₁ hz1p).ne'
  have hm' : C * (R z₁ - R z₀) = 0 := by linear_combination hb₁ - hb₀
  have hC := (mul_eq_zero.mp hm').resolve_right (sub_ne_zero.mpr hr.ne')
  simp [hC] at hb₀
  exact ⟨by simpa [G, hC, hb₀] using g₀, hb₀, hC⟩

noncomputable def arcPlane (h k A B C D x : ℝ) : ℝ :=
  A * x ^ (1 / 3 : ℝ) + B * (x + h) ^ (1 / 3 : ℝ) + C * (x + k) ^ (1 / 3 : ℝ) - D

private noncomputable def normalizedShift (h x : ℝ) : ℝ :=
  x ^ (2 / 3 : ℝ) * (x + h) ^ (-(2 / 3) : ℝ)

private noncomputable def shiftDerivative (h x : ℝ) : ℝ :=
  (2 / 3 : ℝ) * h * x ^ (-(1 / 3) : ℝ) * (x + h) ^ (-(5 / 3) : ℝ)

private theorem add_rpow_deriv (h x r : ℝ) (hp : 0 < x + h) :
    HasDerivAt (fun z ↦ (z + h) ^ r) (r * (x + h) ^ (r - 1)) x := by
  have hd := (Real.hasDerivAt_rpow_const (x := x + h) (p := r) (Or.inl hp.ne')).comp x
    ((hasDerivAt_id x).add_const h)
  change HasDerivAt (fun z ↦ (z + h) ^ r) (r * (x + h) ^ (r - 1) * 1) x at hd
  simpa only [mul_one] using hd

private theorem normalizedShift_deriv (h x : ℝ) (hx : 0 < x) (hh : 0 < h) :
    HasDerivAt (normalizedShift h) (shiftDerivative h x) x := by
  have hxh : 0 < x + h := by linarith
  have hs := (Real.hasDerivAt_rpow_const (x := x) (p := 2 / 3) (Or.inl hx.ne')).mul
    (add_rpow_deriv h x (-(2 / 3)) hxh)
  rw [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num,
      show (-(2 / 3) : ℝ) - 1 = -(5 / 3) by norm_num] at hs
  have hD : (2 / 3 : ℝ) * x ^ (-(1 / 3) : ℝ) * (x + h) ^ (-(2 / 3) : ℝ) +
      x ^ (2 / 3 : ℝ) * (-(2 / 3 : ℝ) * (x + h) ^ (-(5 / 3) : ℝ)) =
      shiftDerivative h x := by
    unfold shiftDerivative
    rw [show x ^ (2 / 3 : ℝ) = x ^ (-(1 / 3) + 1 : ℝ) by congr 1; norm_num,
        show (x + h) ^ (-(2 / 3) : ℝ) = (x + h) ^ (-(5 / 3) + 1 : ℝ) by
          congr 1; norm_num,
        Real.rpow_add_one hx.ne', Real.rpow_add_one hxh.ne']
    ring
  rw [hD] at hs
  exact hs

private noncomputable def derivativeRatio (h k x : ℝ) : ℝ :=
  (k / h) * ((x + h) / (x + k)) ^ (5 / 3 : ℝ)

private theorem shift_derivative_ratio {h k x : ℝ} (hh : 0 < h) (hk : h < k) (hx : 0 < x) :
    shiftDerivative k x = shiftDerivative h x * derivativeRatio h k x := by
  have hxh : 0 < x + h := by linarith
  have hxk : 0 < x + k := by linarith
  unfold shiftDerivative derivativeRatio
  rw [Real.div_rpow hxh.le hxk.le, Real.rpow_neg hxh.le, Real.rpow_neg hxk.le]
  field_simp [hh.ne', (Real.rpow_pos_of_pos hxh (5 / 3 : ℝ)).ne']

private theorem ratio_strictMono {h k : ℝ} (hh : 0 < h) (hk : h < k) :
    StrictMonoOn (derivativeRatio h k) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hxh : 0 < x + h := by linarith
  have hxk : 0 < x + k := by linarith
  have hyk : 0 < y + k := by linarith
  have hr : (x + h) / (x + k) < (y + h) / (y + k) := by
    apply (div_lt_div_iff₀ hxk hyk).2
    have := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hk)
    nlinarith
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) hr (by norm_num))
    (div_pos (hh.trans hk) hh)

private theorem arcPlane_deriv {h k A B C D x : ℝ} (hh : 0 < h) (hk : h < k) (hx : 0 < x) :
    HasDerivAt (arcPlane h k A B C D)
      ((1 / 3 : ℝ) * x ^ (-(2 / 3) : ℝ) *
        (A + B * normalizedShift h x + C * normalizedShift k x)) x := by
  have hxh : 0 < x + h := by linarith
  have hxk : 0 < x + k := by linarith
  have h₀ := Real.hasDerivAt_rpow_const (x := x) (p := 1 / 3) (Or.inl hx.ne')
  have h₁ := add_rpow_deriv h x (1 / 3) hxh
  have h₂ := add_rpow_deriv k x (1 / 3) hxk
  rw [show (1 / 3 : ℝ) - 1 = -(2 / 3) by norm_num] at h₀ h₁ h₂
  have hd := ((((h₀.const_mul A).add (h₁.const_mul B)).add (h₂.const_mul C)).sub_const D)
  have hxunit : x ^ (-(2 / 3) : ℝ) * x ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hD : A * ((1 / 3 : ℝ) * x ^ (-(2 / 3) : ℝ)) +
      B * ((1 / 3 : ℝ) * (x + h) ^ (-(2 / 3) : ℝ)) +
      C * ((1 / 3 : ℝ) * (x + k) ^ (-(2 / 3) : ℝ)) =
      (1 / 3 : ℝ) * x ^ (-(2 / 3) : ℝ) *
        (A + B * normalizedShift h x + C * normalizedShift k x) := by
    dsimp [normalizedShift]
    linear_combination
      -((1 / 3 : ℝ) * (B * (x + h) ^ (-(2 / 3) : ℝ) +
        C * (x + k) ^ (-(2 / 3) : ℝ))) * hxunit
  rw [hD] at hd
  exact hd

/-- A nonzero plane equation cannot vanish at four different positive
points of the real two-gap curve. -/
theorem no_four_positive_plane_points {h k A B C D : ℝ} (hh : 0 < h) (hk : h < k)
    {x₀ x₁ x₂ x₃ : ℝ} (hx₀ : 0 < x₀) (h01 : x₀ < x₁) (h12 : x₁ < x₂)
    (h23 : x₂ < x₃) (hz₀ : arcPlane h k A B C D x₀ = 0)
    (hz₁ : arcPlane h k A B C D x₁ = 0) (hz₂ : arcPlane h k A B C D x₂ = 0)
    (hz₃ : arcPlane h k A B C D x₃ = 0) : A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have ⟨hA, hB, hC⟩ := four_zeros_force_zero_coefficients
    (arcPlane h k A B C D) (fun x ↦ (1 / 3 : ℝ) * x ^ (-(2 / 3) : ℝ))
    (normalizedShift h) (normalizedShift k) (shiftDerivative h) (derivativeRatio h k)
    A B C (fun _ hx ↦ mul_pos (by norm_num) (Real.rpow_pos_of_pos hx _))
    (fun x hx ↦ by
      have : 0 < x + h := by linarith
      unfold shiftDerivative
      positivity)
    (ratio_strictMono hh hk) (fun _ ↦ arcPlane_deriv hh hk)
    (fun x hx ↦ normalizedShift_deriv h x hx hh)
    (fun x hx ↦ shift_derivative_ratio hh hk hx ▸ normalizedShift_deriv k x hx (hh.trans hk))
    hx₀ h01 h12 h23 hz₀ hz₁ hz₂ hz₃
  exact ⟨hA, hB, hC, by simpa [arcPlane, hA, hB, hC] using hz₀⟩

/-- In the projection forgetting each row midpoint, the first two rows
reduce to a common quadratic parameter. -/
theorem midpoint_normal_form (s d : ℚ) :
    (s + d)^3 - (s - d)^3 = 6 * d * s^2 + 2 * d^3 := by ring

/-- Factoring out the marked point in homogeneous line coordinates. -/
theorem homogeneous_cubic_factor (a b d e s t : ℚ) :
    (s * b + t * e)^3 - (s * a + t * d)^3 - (b^3 - a^3) * s^3 =
      t * (3 * (b^2 * e - a^2 * d) * s^2 + 3 * (b * e^2 - a * d^2) * s * t +
        (e^3 - d^3) * t^2) := by ring

/-- Every common residual point has zero quadratic resultant, including
points at infinity on the secant line. -/
theorem common_residual_resultant {a b c d e f s t : ℚ}
    (hpoint : s ≠ 0 ∨ t ≠ 0)
    (h₁ : a * t^2 + b * t * s + c * s^2 = 0)
    (h₂ : d * t^2 + e * t * s + f * s^2 = 0) :
    (a * f - c * d)^2 - (a * e - b * d) * (b * f - c * e) = 0 := by
  by_cases hs : s = 0
  · have ht := hpoint.resolve_left (fun hn ↦ hn hs)
    rw [hs] at h₁ h₂
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at h₁ h₂
    have ha := (mul_eq_zero.mp h₁).resolve_right (pow_ne_zero _ ht)
    have hd := (mul_eq_zero.mp h₂).resolve_right (pow_ne_zero _ ht)
    simp [ha, hd]
  by_cases ht : t = 0
  · rw [ht] at h₁ h₂
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, zero_add] at h₁ h₂
    have hc := (mul_eq_zero.mp h₁).resolve_right (pow_ne_zero _ hs)
    have hf := (mul_eq_zero.mp h₂).resolve_right (pow_ne_zero _ hs)
    simp [hc, hf]
  have hL : s * ((a * e - b * d) * t + (a * f - c * d) * s) = 0 := by
    linear_combination a * h₂ - d * h₁
  have hM : t * ((a * f - c * d) * t + (b * f - c * e) * s) = 0 := by
    linear_combination f * h₁ - c * h₂
  have hLs := (mul_eq_zero.mp hL).resolve_left hs
  have hMt := (mul_eq_zero.mp hM).resolve_left ht
  have hR : s * ((a * f - c * d)^2 - (a * e - b * d) * (b * f - c * e)) = 0 := by
    linear_combination (a * f - c * d) * hLs - (a * e - b * d) * hMt
  exact (mul_eq_zero.mp hR).resolve_left hs

/-- The intersection of the two discriminant pencils could share only
the line d₀ = 0. This restricts each quartic on that line. -/
theorem discriminant_at_zero_pivot (a d : ℚ) :
    9 * (a * d^2)^2 - 12 * (a^2 * d) * d^3 = -3 * a^2 * d^4 := by ring

#print axioms step_decreases
#print axioms cube_step_lt_gap
#print axioms weight_conic
#print axioms chord_factor
#print axioms weight_increases
#print axioms secant_equation
#print axioms different_secants
#print axioms no_third_on_chord
#print axioms one_cubic_wrong_sign
#print axioms residual_transposition
#print axioms four_zeros_force_zero_coefficients
#print axioms no_four_positive_plane_points
#print axioms midpoint_normal_form
#print axioms homogeneous_cubic_factor
#print axioms common_residual_resultant
#print axioms discriminant_at_zero_pivot

end OMA.SemiMagicCubes.WholeSquareCollisionProjection
