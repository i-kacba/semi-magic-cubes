import WholeSquareRarityArchimedean

/-! Face charts, collision directions, and the radial integrals in the real density. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityRealBoundary

open WholeSquareRarityArchimedean
open MeasureTheory Set intervalIntegral

abbrev Angular := Fin 4 → ℝ

/-- Order is the base value, the first row gap, and the two column gaps
after dividing by their sum. The second row gap is the large coordinate. -/
def rowChart (w ρ : ℝ) (θ : Angular) : Chart :=
  ![w*ρ*θ 0, w*ρ*θ 1, w*(1-ρ), w*ρ*θ 2, w*ρ*θ 3]

def swapAxes (x : Chart) : Chart := ![x 0, x 3, x 4, x 1, x 2]

theorem swap_values (x : Chart) (i j : Fin 3) :
    value (swapAxes x) (i,j) = value x (j,i) := by
  fin_cases i <;> fin_cases j <;> simp [value, swapAxes] <;> ring

def faceCoeff (c : Cell) (k : Fin 4) : ℕ :=
  if c.1 = 2 then
    if (k = 2 ∧ c.2 = 0) ∨ (k = 3 ∧ c.2 ≤ 1) then 1 else 0
  else
    if k = 0 ∨ (k = 1 ∧ c.1 = 1) ∨ (k = 2 ∧ 1 ≤ c.2) ∨ (k = 3 ∧ 2 ≤ c.2)
      then 1 else 0

def faceForm (θ : Angular) (c : Cell) : ℝ :=
  ∑ k : Fin 4, (faceCoeff c k : ℝ)*θ k

theorem row_values (w ρ : ℝ) (θ : Angular) (total : ∑ k, θ k = 1) (c : Cell) :
    value (rowChart w ρ θ) c =
      if c.1 = 2 then w*(1-ρ*faceForm θ c) else w*ρ*faceForm θ c := by
  have ht : θ 0 + θ 1 + θ 2 + θ 3 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using total
  have ht' := congrArg (fun z : ℝ => w*ρ*z) ht
  obtain ⟨i,j⟩ := c
  fin_cases i <;> fin_cases j <;>
    simp +decide [rowChart, value, faceForm, faceCoeff, Fin.sum_univ_succ] <;>
    nlinarith only [ht']

theorem faceCoeff_le (c : Cell) (k : Fin 4) : faceCoeff c k ≤ 1 := by
  unfold faceCoeff
  split <;> split <;> decide

theorem faceForm_bounds (θ : Angular) (nn : ∀ k, 0 ≤ θ k) (total : ∑ k, θ k = 1)
    (c : Cell) : 0 ≤ faceForm θ c ∧ faceForm θ c ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (nn k)
  · rw [← total]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_of_le_one_left (nn k) (by exact_mod_cast faceCoeff_le c k)

theorem low_form_nonzero : ∀ c : Cell, c.1 ≠ 2 → ∃ k, faceCoeff c k ≠ 0 := by
  decide +kernel

/-- Each pair within either value group yields a nonzero angular linear form.
Pairs between the groups are covered by the separation lemma. -/
theorem same_group_direction :
    ∀ c d : Cell, c ≠ d → (c.1 = 2 ↔ d.1 = 2) →
      ∃ k, faceCoeff c k ≠ faceCoeff d k := by
  decide +kernel

theorem separate_groups (w ρ : ℝ) (θ : Angular) (w0 : 0 ≤ w) (ρ0 : 0 ≤ ρ)
    (ρcap : ρ ≤ 1/4) (nn : ∀ k, 0 ≤ θ k) (total : ∑ k, θ k = 1)
    {c d : Cell} (lc : c.1 ≠ 2) (hd : d.1 = 2) :
    w/2 ≤ value (rowChart w ρ θ) d - value (rowChart w ρ θ) c := by
  rw [row_values _ _ _ total, row_values _ _ _ total, if_pos hd, if_neg lc]
  have ccap := (faceForm_bounds θ nn total c).2
  have dcap := (faceForm_bounds θ nn total d).2
  have cp := mul_le_mul_of_nonneg_left ccap (mul_nonneg w0 ρ0)
  have dp := mul_le_mul_of_nonneg_left dcap (mul_nonneg w0 ρ0)
  have rp := mul_le_mul_of_nonneg_left ρcap w0
  linarith only [cp, dp, rp]

/-- The weighted angular sectors have a positive margin at exponent 12/11.
On a five-variable sector this also covers the fourth ratio off the critical faces. -/
theorem lp_deficits (σ : Equiv.Perm Coord) :
    (3/11:ℝ) ≤ 1-(8/11:ℝ)*enclosed (initialCoords σ 1) ∧
    (6/11:ℝ) ≤ 2-(8/11:ℝ)*enclosed (initialCoords σ 2) ∧
    (1/11:ℝ) ≤ 3-(8/11:ℝ)*enclosed (initialCoords σ 3) ∧
    (enclosed (initialCoords σ 4) ≠ 6 →
      (20/11:ℝ) ≤ 4-(8/11:ℝ)*enclosed (initialCoords σ 4)) := by
  have a : (enclosed (initialCoords σ 1):ℝ) ≤ 1 := by
    exact_mod_cast (subset_profiles (initialCoords σ 1)).1 (prefix_card σ 1)
  have b : (enclosed (initialCoords σ 2):ℝ) ≤ 2 := by
    exact_mod_cast (subset_profiles (initialCoords σ 2)).2.1 (prefix_card σ 2)
  have c : (enclosed (initialCoords σ 3):ℝ) ≤ 4 := by
    exact_mod_cast (subset_profiles (initialCoords σ 3)).2.2.1 (prefix_card σ 3)
  refine ⟨by linarith, by linarith, by linarith, fun h => ?_⟩
  have d : (enclosed (initialCoords σ 4):ℝ) ≤ 3 := by
    exact_mod_cast (subset_profiles (initialCoords σ 4)).2.2.2.2 (prefix_card σ 4) h
  linarith

theorem base_moment_deficits (σ : Equiv.Perm Coord) :
    (1/12:ℝ) ≤ deficit 1 (enclosed (initialCoords σ 1)) - 1/4 ∧
    (5/12:ℝ) ≤ deficit 2 (enclosed (initialCoords σ 2)) - 1/4 ∧
    (1/12:ℝ) ≤ deficit 3 (enclosed (initialCoords σ 3)) - 1/4 := by
  obtain ⟨a,b,c,_,_⟩ := sector_deficits σ
  exact ⟨by linarith, by linarith, by linarith⟩

theorem cube_difference (x y : ℝ) :
    |x^3-y^3| = |x-y| * (x^2+x*y+y^2) := by
  have hn : 0 ≤ x^2+x*y+y^2 := by nlinarith [sq_nonneg (x+y)]
  have he : x^3-y^3 = (x-y)*(x^2+x*y+y^2) := by ring
  rw [he, abs_mul, abs_of_nonneg hn]

theorem cube_gap_le_of_root_gap {x y e : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (x1 : x ≤ 1) (y1 : y ≤ 1) (h : |x-y| ≤ e) :
    |x^3-y^3| ≤ 3*e := by
  rw [cube_difference]
  have bound : x^2+x*y+y^2 ≤ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left x1 x0, mul_le_mul_of_nonneg_left y1 y0,
      mul_le_mul_of_nonneg_left y1 x0, x1, y1]
  exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans (by linarith only [h])

theorem root_gap_le_of_high_cube_gap {x y e : ℝ} (x0 : 1/2 ≤ x) (y0 : 1/2 ≤ y)
    (h : |x^3-y^3| ≤ e) : |x-y| ≤ 4*e/3 := by
  have b : (3/4:ℝ) ≤ x^2+x*y+y^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr x0) (sub_nonneg.mpr y0),
      sq_nonneg (x-1/2), sq_nonneg (y-1/2)]
  rw [cube_difference] at h
  have := (mul_le_mul_of_nonneg_left b (abs_nonneg (x-y))).trans h
  linarith

/-- The Jacobian of the angular change cancels the scale of the six small values. -/
theorem six_weight_scale {p m : ℝ} (pp : 0 < p) (m0 : 0 ≤ m) :
    p^4 * (p^6*m)^(-(2/3):ℝ) = m^(-(2/3):ℝ) := by
  rw [Real.mul_rpow (by positivity : 0 ≤ p^6) m0,
    ← Real.rpow_natCast_mul pp.le]
  norm_num [show (6:ℝ)*(-(2/3):ℝ) = -4 by norm_num, Real.rpow_neg pp.le]
  field_simp

theorem shell_radial : (∫ w in (1:ℝ)..8, w^((-2):ℝ)) = 7/8 := by
  have h : (0:ℝ) ∉ Set.uIcc (1:ℝ) 8 := by
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤8)]
    norm_num
  rw [integral_rpow (Or.inr ⟨by norm_num,h⟩)]
  norm_num [Real.rpow_neg_one]

/-- Integrating a slab power on a radial annulus has bounded cost. -/
theorem power_tail {a b k : ℝ} (ap : 0 < a) (ab : a ≤ b) (kp : 0 < k) :
    (∫ ρ in a..b, ρ^(-k-1)) ≤ a^(-k)/k := by
  have h : (0:ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le ab]
    intro h
    exact ap.not_ge h.1
  rw [integral_rpow (Or.inr ⟨by linarith, h⟩)]
  rw [sub_add_cancel]
  have hb : 0 ≤ b^(-k) := Real.rpow_nonneg (ap.le.trans ab) _
  rw [div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ hb) kp.le

theorem integer_spacing_log {H : ℝ} (Hp : 0 < H) :
    Real.log (1/(H⁻¹)^3) - Real.log (H⁻¹/(H⁻¹)^3) = Real.log H := by
  have hp : 0 < H⁻¹ := inv_pos.mpr Hp
  rw [Real.log_div one_ne_zero (pow_ne_zero _ hp.ne'),
    Real.log_div hp.ne' (pow_ne_zero _ hp.ne'), Real.log_one, Real.log_inv]
  ring

theorem exact_log_coefficients (β : ℝ) :
    3/((3:ℝ)^9) * (7/8) * (2*(β^3/6)) = 7*β^3/(8*(3:ℝ)^9) ∧
    1/((3:ℝ)^9) * (7/8) * (2*(β^3/6)) = 7*β^3/(24*(3:ℝ)^9) := by
  constructor <;> ring


/-- The measure-critical sectors are exactly the two outer-gap charts. -/
theorem critical_top (σ : Equiv.Perm Coord) :
    criticalSector σ ↔ σ 4 = 2 ∨ σ 4 = 4 := by
  have top : ∀ i : Coord, ¬i < 4 ↔ i = 4 := by decide +kernel
  have ht (i : Coord) : i ∉ initialCoords σ 4 ↔ σ 4 = i := by
    rw [mem_prefix, top]
    constructor
    · intro h
      simpa using (congrArg σ h).symm
    · intro h
      simpa using congrArg σ.symm h.symm
  unfold criticalSector
  rw [((subset_profiles (initialCoords σ 4)).2.2.2.1 (prefix_card σ 4)), ht, ht]

/-- At the boundary the high-row adjacent value gaps read the two column coordinates. -/
theorem high_adjacent (w ρ : ℝ) (θ : Angular) :
    value (rowChart w ρ θ) (2,1) - value (rowChart w ρ θ) (2,0) = w*ρ*θ 2 ∧
    value (rowChart w ρ θ) (2,2) - value (rowChart w ρ θ) (2,1) = w*ρ*θ 3 := by
  constructor <;> simp [value, rowChart]

/-- Clipping the logarithm at zero costs only the log of the angular cutoff. -/
theorem clipped_log_error {x y : ℝ} (xp : 0 < x) (yp : 0 < y) (y1 : y ≤ 1) :
    0 ≤ max 0 (Real.log x) - max 0 (Real.log (x*y)) ∧
    max 0 (Real.log x) - max 0 (Real.log (x*y)) ≤ -Real.log y := by
  have h := Real.log_nonpos yp.le y1
  rw [Real.log_mul xp.ne' yp.ne']
  constructor
  · have m := max_le_max_left 0 (show Real.log x + Real.log y ≤ Real.log x by linarith)
    linarith only [m]
  · rcases le_total 0 (Real.log x) with hx|hx
    · rw [max_eq_right hx]
      linarith only [le_max_right 0 (Real.log x + Real.log y)]
    · rw [max_eq_left hx, max_eq_left (show Real.log x + Real.log y ≤ 0 by linarith)]
      linarith


theorem zero_on_support (x : Chart) (nn : ∀ k, 0 ≤ x k) (c : Cell) :
    value x c = 0 ↔ ∀ k ∈ support c, x k = 0 := by
  rw [value_support]
  constructor
  · intro hs k hk
    have le := Finset.single_le_sum (f := x) (fun i _ => nn i) hk
    exact le_antisymm (hs ▸ le) (nn k)
  · exact Finset.sum_eq_zero

/-- Dilation of the five values contributes the inverse first power of
their dilation, or the inverse cube of the root dilation. -/
theorem nine_weight_scale {z m : ℝ} (zp : 0 < z) (m0 : 0 ≤ m) :
    z^5 * (z^9*m)^(-(2/3):ℝ) = z⁻¹ * m^(-(2/3):ℝ) := by
  rw [Real.mul_rpow (by positivity : 0 ≤ z^9) m0,
    ← Real.rpow_natCast_mul zp.le]
  norm_num [show (9:ℝ)*(-(2/3):ℝ) = -6 by norm_num, Real.rpow_neg zp.le]
  field_simp

theorem cube_gap_ge_cube_root_gap {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
    |x-y|^3 ≤ |x^3-y^3| := by
  rw [cube_difference, pow_succ]
  have h : |x - y|^2 ≤ x^2+x*y+y^2 := by
    rw [sq_abs]
    nlinarith only [mul_nonneg x0 y0]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))

#print axioms swap_values
#print axioms row_values
#print axioms faceForm_bounds
#print axioms low_form_nonzero
#print axioms same_group_direction
#print axioms separate_groups
#print axioms lp_deficits
#print axioms base_moment_deficits
#print axioms cube_gap_le_of_root_gap
#print axioms root_gap_le_of_high_cube_gap
#print axioms six_weight_scale
#print axioms shell_radial
#print axioms power_tail
#print axioms integer_spacing_log
#print axioms exact_log_coefficients
#print axioms critical_top
#print axioms high_adjacent
#print axioms clipped_log_error
#print axioms zero_on_support
#print axioms nine_weight_scale
#print axioms cube_gap_ge_cube_root_gap

end OMA.SemiMagicCubes.WholeSquareRarityRealBoundary
