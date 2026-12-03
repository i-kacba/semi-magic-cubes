import ResearchClaims

/-! Simultaneous real linear forms from two exact center-span keys. -/
namespace OMA.SemiMagicCubes.WholeSquareCenterSimultaneous

open ResearchClaims

abbrev I := Fin 3

noncomputable def key (g : Grid ℝ) (i j : I) : ℝ :=
  (g i j ^ 3 - g 0 0 ^ 3) / (g 2 2 ^ 3 - g 0 0 ^ 3)

theorem key_additive {g : Grid ℝ} (hg : SortedRootGrid g) (i j : I) :
    key g i j = key g i 0 + key g 0 j := by
  unfold key
  rw [← add_div]
  congr 1
  linear_combination hg.2.2.2.2 i j

private theorem between {g : Grid ℝ} (hg : SortedRootGrid g) {i j : I}
    (h₀ : (i, j) ≠ (0, 0)) (h₂ : (i, j) ≠ (2, 2)) :
    g 0 0 < g i j ∧ g i j < g 2 2 := by
  have i0 : (0 : I) ≤ i := Nat.zero_le i.val
  have j0 : (0 : I) ≤ j := Nat.zero_le j.val
  have i2 : i ≤ Fin.last 2 := Fin.le_last i
  have j2 : j ≤ Fin.last 2 := Fin.le_last j
  have bot := ((hg.2.2.1 0).monotone j0).trans ((hg.2.2.2.1 j).monotone i0)
  have top := ((hg.2.2.1 i).monotone j2).trans ((hg.2.2.2.1 2).monotone i2)
  have hb : g 0 0 ≠ g i j := fun e => h₀
    (Prod.ext (hg.1 e.symm).1 (hg.1 e.symm).2)
  have ht : g i j ≠ g 2 2 := fun e => h₂
    (Prod.ext (hg.1 e).1 (hg.1 e).2)
  exact ⟨lt_of_le_of_ne bot hb, lt_of_le_of_ne top ht⟩

theorem key_range {g : Grid ℝ} (hg : SortedRootGrid g) {i j : I}
    (h₀ : (i, j) ≠ (0, 0)) (h₂ : (i, j) ≠ (2, 2)) :
    0 < key g i j ∧ key g i j < 1 := by
  have b := between hg h₀ h₂
  let mono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have lo : 0 < g i j ^ 3 - g 0 0 ^ 3 := sub_pos.mpr (mono b.1)
  have hi : g i j ^ 3 - g 0 0 ^ 3 < g 2 2 ^ 3 - g 0 0 ^ 3 :=
    sub_lt_sub_right (mono b.2) _
  exact ⟨div_pos lo (lo.trans hi), (div_lt_one (lo.trans hi)).mpr hi⟩

theorem key_distinct {g : Grid ℝ} (hg : SortedRootGrid g) {i j k l : I}
    (h : (i, j) ≠ (k, l)) : key g i j ≠ key g k l := by
  have aZ := (between hg (i := 1) (j := 1) (by decide) (by decide)).1.trans
    (between hg (i := 1) (j := 1) (by decide) (by decide)).2
  let mono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  intro e
  have c := (div_left_inj' (sub_ne_zero.mpr (mono aZ).ne')).mp e
  have eq : g i j ^ 3 = g k l ^ 3 := by linarith only [c]
  have r := mono.injective eq
  exact h (Prod.ext (hg.1 r).1 (hg.1 r).2)

noncomputable def slope (α : ℝ) : ℝ := (1 - α ^ 3) / α ^ 3

noncomputable def linearError (Z y α : ℝ) : ℝ := (y / α - Z) / slope α

private def weight (x : ℝ) : ℝ := x ^ 2 + x + 1

private theorem weight_ge {x : ℝ} (hx : 1 ≤ x) : 3 ≤ weight x := by
  unfold weight
  nlinarith only [hx, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 1 by linarith)]

private theorem exact_error {Z t c x : ℝ} (cx : 0 < c) (hx : 1 ≤ x)
    (e : x ^ 3 = 1 + c * t) : Z * (x - 1) / c = Z * t / weight x := by
  have h := (show 0 < (3 : ℝ) by norm_num).trans_le (weight_ge hx)
  apply (div_eq_div_iff cx.ne' h.ne').mpr
  unfold weight
  linear_combination Z * e

/-- Cross-multiplied identity controlling both the upper and lower bounds
on the difference of the two first-order errors. -/
theorem error_difference_identity {Z t c d x y : ℝ} (cp : 0 < c) (dp : 0 < d)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (ex : x ^ 3 = 1 + c * t) (ey : y ^ 3 = 1 + d * t) :
    (Z * (x - 1) / c - Z * (y - 1) / d) *
      ((x ^ 2 + x + 1) * (y ^ 2 + y + 1) * (x ^ 2 + x * y + y ^ 2)) =
      Z * (d - c) * t ^ 2 * (x + y + 1) := by
  have wx := weight_ge hx
  have wy := weight_ge hy
  have wxp : 0 < weight x := by linarith
  have wyp : 0 < weight y := by linarith
  rw [exact_error cp hx ex, exact_error dp hy ey]
  let B := x ^ 2 + x * y + y ^ 2
  change (Z * t / weight x - Z * t / weight y) * (weight x * weight y * B) = _
  have xy : (y - x) * B = (d - c) * t := by
    dsimp [B]
    linear_combination ey - ex
  have h : (Z * t / weight x - Z * t / weight y) * (weight x * weight y) =
      Z * t * (y - x) * (x + y + 1) := by
    field_simp [wxp.ne', wyp.ne']
    unfold weight
    ring
  linear_combination B * h + (Z * t * (x + y + 1)) * xy

/-- After subtracting the first-order normalized errors, the exact difference
has a second factor of the common small parameter. -/
theorem error_difference {Z t c d x y : ℝ} (Zp : 0 < Z) (tp : 0 < t)
    (cp : 0 < c) (dp : 0 < d) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ex : x ^ 3 = 1 + c * t) (ey : y ^ 3 = 1 + d * t) :
    |Z * (x - 1) / c - Z * (y - 1) / d| ≤ Z * |d - c| * t ^ 2 / 9 := by
  have wx := weight_ge hx
  have wy := weight_ge hy
  have wxp : 0 < weight x := by linarith
  have wyp : 0 < weight y := by linarith
  let B := x ^ 2 + x * y + y ^ 2
  have bx : x + y + 1 ≤ B := by
    dsimp [B]
    have x0 : 0 ≤ x := by linarith
    have y0 : 0 ≤ y := by linarith
    nlinarith only [mul_nonneg x0 (sub_nonneg.mpr hx),
      mul_nonneg y0 (sub_nonneg.mpr hy), mul_nonneg (sub_nonneg.mpr hx) y0, hy]
  have sp : 0 < x + y + 1 := by linarith
  have bp : 0 < B := sp.trans_le bx
  have mul9 : (9 : ℝ) ≤ weight x * weight y := by
    have w := mul_le_mul wx wy (by norm_num : (0 : ℝ) ≤ 3) wxp.le
    norm_num at w
    exact w
  have bound : 9 * (x + y + 1) ≤ weight x * weight y * B :=
    mul_le_mul mul9 bx sp.le (mul_nonneg wxp.le wyp.le)
  have eq : (Z * (x - 1) / c - Z * (y - 1) / d) * (weight x * weight y * B) =
      Z * (d - c) * t ^ 2 * (x + y + 1) :=
    error_difference_identity cp dp hx hy ex ey
  have absEq := congrArg (fun u : ℝ => |u|) eq
  have pos : 0 < weight x * weight y * B := by positivity
  rw [abs_mul, abs_of_pos pos, abs_mul, abs_mul, abs_mul,
    abs_of_pos Zp, abs_of_pos (pow_pos tp 2), abs_of_pos sp] at absEq
  have divide := (eq_div_iff pos.ne').mpr absEq
  rw [divide]
  apply (div_le_div_iff₀ pos (by norm_num)).mpr
  have h := mul_le_mul_of_nonneg_left bound (show 0 ≤ Z * |d - c| * t ^ 2 by positivity)
  convert h using 1
  ring

private theorem scaled_cube {a Z y α : ℝ} (Zp : 0 < Z) (αp : 0 < α)
    (e : y ^ 3 = α ^ 3 * Z ^ 3 + (1 - α ^ 3) * a ^ 3) :
    (y / (α * Z)) ^ 3 = 1 + slope α * (a / Z) ^ 3 := by
  unfold slope
  rw [div_pow, e, div_pow]
  field_simp [αp.ne', Zp.ne']

private theorem scaled_error {Z y α : ℝ} (Zp : 0 < Z) (αp : 0 < α) :
    Z * (y / (α * Z) - 1) / slope α = linearError Z y α := by
  unfold linearError
  congr 1
  field_simp [Zp.ne', αp.ne']

/-- Raw product of the three triangular forms on the common-denominator vector.
No approximation or bound on the rational coefficients is assumed. -/
theorem simultaneous_product {a Z y₁ y₂ α₁ α₂ : ℝ}
    (ap : 0 < a) (Zp : 0 < Z) (p₁ : 0 < α₁) (p₂ : 0 < α₂)
    (l₁ : α₁ < 1) (l₂ : α₂ < 1)
    (e₁ : y₁ ^ 3 = α₁ ^ 3 * Z ^ 3 + (1 - α₁ ^ 3) * a ^ 3)
    (e₂ : y₂ ^ 3 = α₂ ^ 3 * Z ^ 3 + (1 - α₂ ^ 3) * a ^ 3) :
    27 * Z ^ 6 *
      |Z * linearError Z y₁ α₁ * (linearError Z y₁ α₁ - linearError Z y₂ α₂)| ≤
      |slope α₂ - slope α₁| * a ^ 9 := by
  let t := (a / Z) ^ 3
  let x := y₁ / (α₁ * Z)
  let y := y₂ / (α₂ * Z)
  let mono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have tp : 0 < t := by dsimp [t]; positivity
  have pc₁ : 0 < slope α₁ := div_pos (sub_pos.mpr (by simpa using mono l₁)) (pow_pos p₁ 3)
  have pc₂ : 0 < slope α₂ := div_pos (sub_pos.mpr (by simpa using mono l₂)) (pow_pos p₂ 3)
  have ex : x ^ 3 = 1 + slope α₁ * t := scaled_cube Zp p₁ e₁
  have ey : y ^ 3 = 1 + slope α₂ * t := scaled_cube Zp p₂ e₂
  have hx : 1 ≤ x := mono.le_iff_le.mp (by rw [ex]; simpa using (mul_pos pc₁ tp).le)
  have hy : 1 ≤ y := mono.le_iff_le.mp (by rw [ey]; simpa using (mul_pos pc₂ tp).le)
  have lin₁ : Z * (x - 1) / slope α₁ = linearError Z y₁ α₁ := scaled_error Zp p₁
  have lin₂ : Z * (y - 1) / slope α₂ = linearError Z y₂ α₂ := scaled_error Zp p₂
  have dif := error_difference Zp tp pc₁ pc₂ hx hy ex ey
  rw [lin₁, lin₂] at dif
  have wt := weight_ge hx
  have wp : 0 < weight x := by linarith
  have first : |linearError Z y₁ α₁| ≤ Z * t / 3 := by
    rw [← lin₁, exact_error pc₁ hx ex, abs_of_pos (div_pos (mul_pos Zp tp) wp)]
    exact div_le_div_of_nonneg_left (mul_pos Zp tp).le (by norm_num) wt
  have prod := mul_le_mul first dif (abs_nonneg _) (by positivity)
  have scaled := mul_le_mul_of_nonneg_left prod (show 0 ≤ 27 * Z ^ 6 * Z by positivity)
  rw [abs_mul, abs_mul, abs_of_pos Zp]
  calc
    _ = (27 * Z ^ 6 * Z) * (|linearError Z y₁ α₁| *
        |linearError Z y₁ α₁ - linearError Z y₂ α₂|) := by ring
    _ ≤ (27 * Z ^ 6 * Z) * (Z * t / 3 * (Z * |slope α₂ - slope α₁| * t ^ 2 / 9)) := scaled
    _ = _ := by
      dsimp [t]
      field_simp [Zp.ne']
      ring

/-- Any two nonendpoint positions feed the triangular forms on an
arbitrary full grid. The real cube roots of the two ratios are supplied. -/
theorem grid_simultaneous_product {g : Grid ℝ} (hg : SortedRootGrid g)
    {i j k l : I} (ij₀ : (i, j) ≠ (0, 0)) (ij₂ : (i, j) ≠ (2, 2))
    (kl₀ : (k, l) ≠ (0, 0)) (kl₂ : (k, l) ≠ (2, 2))
    {α₁ α₂ : ℝ} (h₁ : α₁ ^ 3 = key g i j) (h₂ : α₂ ^ 3 = key g k l) :
    let Z := g 2 2
    let a := g 0 0
    27 * Z ^ 6 *
      |Z * linearError Z (g i j) α₁ *
        (linearError Z (g i j) α₁ - linearError Z (g k l) α₂)| ≤
      |slope α₂ - slope α₁| * a ^ 9 := by
  have b := between hg ij₀ ij₂
  let mono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have span : 0 < g 2 2 ^ 3 - g 0 0 ^ 3 := sub_pos.mpr (mono (b.1.trans b.2))
  have r₁ := key_range hg ij₀ ij₂
  have r₂ := key_range hg kl₀ kl₂
  have p₁ : 0 < α₁ := mono.lt_iff_lt.mp (by rw [h₁]; simpa using r₁.1)
  have p₂ : 0 < α₂ := mono.lt_iff_lt.mp (by rw [h₂]; simpa using r₂.1)
  have l₁ : α₁ < 1 := mono.lt_iff_lt.mp (by rw [h₁]; simpa using r₁.2)
  have l₂ : α₂ < 1 := mono.lt_iff_lt.mp (by rw [h₂]; simpa using r₂.2)
  have e₁ := (eq_div_iff span.ne').mp h₁
  have e₂ := (eq_div_iff span.ne').mp h₂
  exact simultaneous_product (hg.2.1 0 0) (hg.2.1 2 2) p₁ p₂ l₁ l₂
    (by linear_combination -e₁) (by linear_combination -e₂)

#print axioms key_additive
#print axioms key_range
#print axioms key_distinct
#print axioms error_difference_identity
#print axioms error_difference
#print axioms simultaneous_product
#print axioms grid_simultaneous_product

end OMA.SemiMagicCubes.WholeSquareCenterSimultaneous
