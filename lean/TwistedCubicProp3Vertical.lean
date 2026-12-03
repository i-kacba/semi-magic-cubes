import TwistedCubicProp3Rows

/-!
# Proposition 3: no admissible solution on a vertical line

For every pattern other than the cycles `120` and `201` (excluded in `TwistedCubicProp3Rows`):
an admissible solution cannot have `x₁ = x₂ = x₃ = 0`, i.e. all four points on the imaginary axis.
With `x = 0` each row reduces to a cubic `r_m(y) = 0`. Each proof is a factor-splitting
certificate from Singular, `twisted_cubic_prop3_trees`: an element of `(r₀, r₁, r₂)`, given with its
cofactors, factors into terms that vanish only when `yᵢ = yⱼ`, `yᵢ = 1` or some `yᵢ ≤ 0`.
-/

namespace OMA.SemiMagicCubes.TwistedCubicProp3

noncomputable section

theorem vert_facts {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    0 < y1 ∧ 0 < y2 ∧ 0 < y3 ∧ y1 - y2 ≠ 0 ∧ y1 - y3 ≠ 0 ∧ y2 - y3 ≠ 0 ∧ y1 - 1 ≠ 0 ∧
      y2 - 1 ≠ 0 ∧ y3 - 1 ≠ 0 := by
  obtain ⟨hy, hi⟩ := hA
  have e : ∀ i j : Fin 4, i ≠ j → pts 0 y1 0 y2 0 y3 i ≠ pts 0 y1 0 y2 0 y3 j :=
    fun i j h q => h (hi q)
  refine ⟨by simpa [pts] using hy 1, by simpa [pts] using hy 2, by simpa [pts] using hy 3,
    fun h => e 1 2 (by decide) ?_, fun h => e 1 3 (by decide) ?_, fun h => e 2 3 (by decide) ?_,
    fun h => e 0 1 (by decide) ?_, fun h => e 0 2 (by decide) ?_, fun h => e 0 3 (by decide) ?_⟩ <;>
    apply Complex.ext <;> simp [pts] <;> linarith

/-- Pattern `100`: no admissible solution with `x = 0`. -/
theorem vert_100 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 1 0 0 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 1).mp h0).2
  rw [show oth 0 1 = (2, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 0).mp h1).2
  rw [show oth 1 0 = (2, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 0).mp h2).2
  rw [show oth 2 0 = (1, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y3) ^ 1 = 0 := by linear_combination ((1 / 2 : ℝ) * y1 * y2 + (1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2 * y3 + (-1 / 2 : ℝ) * y2) * q0 + ((1 / 2 : ℝ) * y3 + (1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 * y3 + (-1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k12 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (-1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    exact k13 (by linear_combination (1 : ℝ) * hf5)

/-- Pattern `101`: no admissible solution with `x = 0`. -/
theorem vert_101 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 1 0 1 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 1).mp h0).2
  rw [show oth 0 1 = (2, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 0).mp h1).2
  rw [show oth 1 0 = (2, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 1).mp h2).2
  rw [show oth 2 1 = (0, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((1 / 2 : ℝ) * y2 + (1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k12 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `103`: no admissible solution with `x = 0`. -/
theorem vert_103 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 1 0 3 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 1).mp h0).2
  rw [show oth 0 1 = (2, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 0).mp h1).2
  rw [show oth 1 0 = (2, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 3).mp h2).2
  rw [show oth 2 3 = (0, 1) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y3 + (-1 : ℝ)) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · rcases mul_eq_zero.mp hp2 with hp4 | hf5
    · have hf6 : ((1 : ℝ) * y3 + (-1 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp4
      exact k03 (by linear_combination (1 : ℝ) * hf6)
    · have hf7 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf5
      exact k12 (by linear_combination (1 : ℝ) * hf7)
  · have hf8 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `121`: no admissible solution with `x = 0`. -/
theorem vert_121 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 1 2 1 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 1).mp h0).2
  rw [show oth 0 1 = (2, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 2).mp h1).2
  rw [show oth 1 2 = (0, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 1).mp h2).2
  rw [show oth 2 1 = (0, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((1 / 2 : ℝ) * y1 * y2 + (-1 / 2 : ℝ) * y1 * y3 + (-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 * y3 + (-1 / 2 : ℝ)) * q1 + ((-1 / 2 : ℝ) * y3 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    have hpos : (0 : ℝ) < ((1 : ℝ) * y2 + (1 : ℝ) * y3) := by positivity
    linarith
  · have hf5 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    exact k12 (by linear_combination (1 : ℝ) * hf5)

/-- Pattern `123`: no admissible solution with `x = 0`. -/
theorem vert_123 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 1 2 3 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 1).mp h0).2
  rw [show oth 0 1 = (2, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 2).mp h1).2
  rw [show oth 1 2 = (0, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 3).mp h2).2
  rw [show oth 2 3 = (0, 1) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    have hpos : (0 : ℝ) < ((1 : ℝ) * y2 + (1 : ℝ) * y3) := by positivity
    linarith
  · have hf5 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    exact k12 (by linear_combination (1 : ℝ) * hf5)

/-- Pattern `130`: no admissible solution with `x = 0`. -/
theorem vert_130 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 1 3 0 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 1).mp h0).2
  rw [show oth 0 1 = (2, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 3).mp h1).2
  rw [show oth 1 3 = (0, 2) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 0).mp h2).2
  rw [show oth 2 0 = (1, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · rcases mul_eq_zero.mp hp2 with hp4 | hf5
    · have hf6 : ((1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp4
      exact hy3.ne' (by linear_combination (1 : ℝ) * hf6)
    · have hf7 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf5
      exact k12 (by linear_combination (1 : ℝ) * hf7)
  · have hf8 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `131`: no admissible solution with `x = 0`. -/
theorem vert_131 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 1 3 1 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 1).mp h0).2
  rw [show oth 0 1 = (2, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 3).mp h1).2
  rw [show oth 1 3 = (0, 2) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 1).mp h2).2
  rw [show oth 2 1 = (0, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    have hpos : (0 : ℝ) < ((1 : ℝ) * y2 + (1 : ℝ) * y3) := by positivity
    linarith
  · have hf5 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    exact k12 (by linear_combination (1 : ℝ) * hf5)

/-- Pattern `133`: no admissible solution with `x = 0`. -/
theorem vert_133 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 1 3 3 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 1).mp h0).2
  rw [show oth 0 1 = (2, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 3).mp h1).2
  rw [show oth 1 3 = (0, 2) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 3).mp h2).2
  rw [show oth 2 3 = (0, 1) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 * y2 + (1 / 2 : ℝ) * y1 * y3 + (-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 * y3 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y3 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    have hpos : (0 : ℝ) < ((1 : ℝ) * y2 + (1 : ℝ) * y3) := by positivity
    linarith
  · have hf5 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    exact k12 (by linear_combination (1 : ℝ) * hf5)

/-- Pattern `200`: no admissible solution with `x = 0`. -/
theorem vert_200 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 2 0 0 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 2).mp h0).2
  rw [show oth 0 2 = (1, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 0).mp h1).2
  rw [show oth 1 0 = (2, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 0).mp h2).2
  rw [show oth 2 0 = (1, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y2 + (-1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 * y2 + (-1 / 2 : ℝ) * y1 * y3 + (1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 * y3 + (1 / 2 : ℝ)) * q1 + ((-1 / 2 : ℝ) * y3 + (-1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k23 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    exact k12 (by linear_combination (1 : ℝ) * hf5)

/-- Pattern `203`: no admissible solution with `x = 0`. -/
theorem vert_203 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 2 0 3 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 2).mp h0).2
  rw [show oth 0 2 = (1, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 0).mp h1).2
  rw [show oth 1 0 = (2, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 3).mp h2).2
  rw [show oth 2 3 = (0, 1) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · rcases mul_eq_zero.mp hp2 with hp4 | hf5
    · have hf6 : ((1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp4
      exact hy3.ne' (by linear_combination (1 : ℝ) * hf6)
    · have hf7 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf5
      exact k12 (by linear_combination (1 : ℝ) * hf7)
  · have hf8 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `220`: no admissible solution with `x = 0`. -/
theorem vert_220 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 2 2 0 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 2).mp h0).2
  rw [show oth 0 2 = (1, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 2).mp h1).2
  rw [show oth 1 2 = (0, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 0).mp h2).2
  rw [show oth 2 0 = (1, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((-1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k12 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `221`: no admissible solution with `x = 0`. -/
theorem vert_221 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 2 2 1 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 2).mp h0).2
  rw [show oth 0 2 = (1, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 2).mp h1).2
  rw [show oth 1 2 = (0, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 1).mp h2).2
  rw [show oth 2 1 = (0, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y3) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 * y2 + (-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2 * y3 + (1 / 2 : ℝ) * y2) * q0 + ((1 / 2 : ℝ) * y3 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 * y3 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k12 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y3) := by positivity
    linarith

/-- Pattern `223`: no admissible solution with `x = 0`. -/
theorem vert_223 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 2 2 3 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 2).mp h0).2
  rw [show oth 0 2 = (1, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 2).mp h1).2
  rw [show oth 1 2 = (0, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 3).mp h2).2
  rw [show oth 2 3 = (0, 1) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y3) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k12 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y3) := by positivity
    linarith

/-- Pattern `230`: no admissible solution with `x = 0`. -/
theorem vert_230 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 2 3 0 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 2).mp h0).2
  rw [show oth 0 2 = (1, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 3).mp h1).2
  rw [show oth 1 3 = (0, 2) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 0).mp h2).2
  rw [show oth 2 0 = (1, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y3 + (-1 : ℝ)) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · rcases mul_eq_zero.mp hp2 with hp4 | hf5
    · have hf6 : ((1 : ℝ) * y3 + (-1 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp4
      exact k03 (by linear_combination (1 : ℝ) * hf6)
    · have hf7 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf5
      exact k12 (by linear_combination (1 : ℝ) * hf7)
  · have hf8 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `231`: no admissible solution with `x = 0`. -/
theorem vert_231 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 2 3 1 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 2).mp h0).2
  rw [show oth 0 2 = (1, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 3).mp h1).2
  rw [show oth 1 3 = (0, 2) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 1).mp h2).2
  rw [show oth 2 1 = (0, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y3) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k12 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y3) := by positivity
    linarith

/-- Pattern `233`: no admissible solution with `x = 0`. -/
theorem vert_233 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 2 3 3 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 2).mp h0).2
  rw [show oth 0 2 = (1, 3) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 3).mp h1).2
  rw [show oth 1 3 = (0, 2) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 3).mp h2).2
  rw [show oth 2 3 = (0, 1) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y3) ^ 1 = 0 := by linear_combination ((1 / 2 : ℝ) * y1 * y2 + (-1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ) * y2 * y3 + (1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y3 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 * y3 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k12 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y3) := by positivity
    linarith

/-- Pattern `300`: no admissible solution with `x = 0`. -/
theorem vert_300 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 3 0 0 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 3).mp h0).2
  rw [show oth 0 3 = (1, 2) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 0).mp h1).2
  rw [show oth 1 0 = (2, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 0).mp h2).2
  rw [show oth 2 0 = (1, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · rcases mul_eq_zero.mp hp2 with hp4 | hf5
    · have hf6 : ((1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp4
      exact hy3.ne' (by linear_combination (1 : ℝ) * hf6)
    · have hf7 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf5
      exact k12 (by linear_combination (1 : ℝ) * hf7)
  · have hf8 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `301`: no admissible solution with `x = 0`. -/
theorem vert_301 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 3 0 1 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 3).mp h0).2
  rw [show oth 0 3 = (1, 2) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 0).mp h1).2
  rw [show oth 1 0 = (2, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 1).mp h2).2
  rw [show oth 2 1 = (0, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y2 + (-1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((-1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k23 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `303`: no admissible solution with `x = 0`. -/
theorem vert_303 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 3 0 3 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 3).mp h0).2
  rw [show oth 0 3 = (1, 2) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 0).mp h1).2
  rw [show oth 1 0 = (2, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 3).mp h2).2
  rw [show oth 2 3 = (0, 1) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y2 + (-1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((1 / 2 : ℝ) * y1 * y2 + (1 / 2 : ℝ) * y1 * y3 + (-1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ) * y2) * q0 + ((1 / 2 : ℝ) * y2 * y3 + (-1 / 2 : ℝ)) * q1 + ((-1 / 2 : ℝ) * y3 + (-1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k23 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `320`: no admissible solution with `x = 0`. -/
theorem vert_320 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 3 2 0 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 3).mp h0).2
  rw [show oth 0 3 = (1, 2) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 2).mp h1).2
  rw [show oth 1 2 = (0, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 0).mp h2).2
  rw [show oth 2 0 = (1, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((-1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k13 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `321`: no admissible solution with `x = 0`. -/
theorem vert_321 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 3 2 1 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 3).mp h0).2
  rw [show oth 0 3 = (1, 2) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 2).mp h1).2
  rw [show oth 1 2 = (0, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 1).mp h2).2
  rw [show oth 2 1 = (0, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y3 + (1 : ℝ)) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · rcases mul_eq_zero.mp hp2 with hp4 | hf5
    · have hf6 : ((1 : ℝ) * y3 + (1 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp4
      have hpos : (0 : ℝ) < ((1 : ℝ) * y3 + (1 : ℝ)) := by positivity
      linarith
    · have hf7 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf5
      exact k12 (by linear_combination (1 : ℝ) * hf7)
  · have hf8 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `323`: no admissible solution with `x = 0`. -/
theorem vert_323 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 3 2 3 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 3).mp h0).2
  rw [show oth 0 3 = (1, 2) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 2).mp h1).2
  rw [show oth 1 2 = (0, 3) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 3).mp h2).2
  rw [show oth 2 3 = (0, 1) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k12 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `330`: no admissible solution with `x = 0`. -/
theorem vert_330 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 3 3 0 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 3).mp h0).2
  rw [show oth 0 3 = (1, 2) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 3).mp h1).2
  rw [show oth 1 3 = (0, 2) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 0).mp h2).2
  rw [show oth 2 0 = (1, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y3) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((1 / 2 : ℝ) * y1 * y2 + (-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2 * y3 + (-1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y3 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 * y3 + (-1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k13 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `331`: no admissible solution with `x = 0`. -/
theorem vert_331 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 3 3 1 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 3).mp h0).2
  rw [show oth 0 3 = (1, 2) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 3).mp h1).2
  rw [show oth 1 3 = (0, 2) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 1).mp h2).2
  rw [show oth 2 1 = (0, 3) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((-1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) * q0 + ((1 / 2 : ℝ) * y2 + (-1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    exact k12 (by linear_combination (1 : ℝ) * hf4)
  · have hf5 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

/-- Pattern `333`: no admissible solution with `x = 0`. -/
theorem vert_333 {y1 y2 y3 : ℝ} (hA : Adm (pts 0 y1 0 y2 0 y3)) :
    ¬ Sys (pts 0 y1 0 y2 0 y3) 3 3 3 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy1, hy2, hy3, k12, k13, k23, k01, k02, k03⟩ := vert_facts hA
  have q0 := ((Row_iff hA.1 0 3).mp h0).2
  rw [show oth 0 3 = (1, 2) from rfl] at q0
  have q1 := ((Row_iff hA.1 1 3).mp h1).2
  rw [show oth 1 3 = (0, 2) from rfl] at q1
  have q2 := ((Row_iff hA.1 2 3).mp h2).2
  rw [show oth 2 3 = (0, 1) from rfl] at q2
  simp only [rowQ, pts] at q0 q1 q2
  have hz1 : ((1 : ℝ) * y3 + (-1 : ℝ)) ^ 1 * ((1 : ℝ) * y1 + (-1 : ℝ) * y2) ^ 1 * ((1 : ℝ) * y1 + (1 : ℝ) * y2) ^ 1 = 0 := by linear_combination ((1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ) * y2) * q0 + ((-1 / 2 : ℝ) * y2 + (1 / 2 : ℝ)) * q1 + ((1 / 2 : ℝ) * y1 + (-1 / 2 : ℝ)) * q2
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · rcases mul_eq_zero.mp hp2 with hp4 | hf5
    · have hf6 : ((1 : ℝ) * y3 + (-1 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp4
      exact k03 (by linear_combination (1 : ℝ) * hf6)
    · have hf7 : ((1 : ℝ) * y1 + (-1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf5
      exact k12 (by linear_combination (1 : ℝ) * hf7)
  · have hf8 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
    linarith

end

end OMA.SemiMagicCubes.TwistedCubicProp3

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_100

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_101

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_103

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_121

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_123

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_130

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_131

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_133

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_200

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_203

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_220

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_221

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_223

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_230

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_231

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_233

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_300

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_301

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_303

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_320

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_321

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_323

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_330

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_331

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms vert_333
