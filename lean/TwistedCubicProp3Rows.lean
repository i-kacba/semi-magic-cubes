import TwistedCubicProp4Grid

/-!
# Proposition 3: the row equations

The setting of `twisted_cubic_hyperbolic.py`. The points are `w₀ = i`, `w₁`, `w₂`, `w₃ = v`, and a
pattern `(c₀, c₁, c₂)` chooses, for each row `m ∈ {0,1,2}`, an index `c_m ≠ m`. With `a, b` the two
remaining indices, row `m` is the script's equation

`(w_m - w_a)(w_m - w_b)(w_m - w̄_c) = (w_m - w̄_a)(w_m - w̄_b)(w_m - w_c)`.

* `rowE_eq`, `Row_iff`: with `d_u = Re w_m - Re w_u`, the difference equals
  `2 Im(w_m) L - 2 i Q`. Here `L` is linear in the real parts and `Q` is quadratic in them with no
  linear term. So for `Im w_m ≠ 0` (the script saturates by `y₁y₂y₃`) the row is `L = Q = 0`.
* `kap_lt`: taking absolute values, `c_m` is the strict hyperbolic nearest neighbour of `w_m`
  among the other three points. `no_cycle_120`, `no_cycle_201`: patterns `120` and `201` have no
  admissible solution.
* `Sys_refl`: the reflection `w ↦ -w̄` preserves every pattern.
* `sol131`, `sol131_neg`: the configuration of Proposition 4 (`TwistedCubicProp4Grid`) and its
  reflection solve pattern `131` and are admissible.
-/

namespace OMA.SemiMagicCubes.TwistedCubicProp3

open ComplexConjugate

noncomputable section

/-! ### One row -/

/-- The script's row equation, as a difference. -/
def rowE (w wa wb wc : ℂ) : ℂ :=
  (w - wa) * (w - wb) * (w - conj wc) - (w - conj wa) * (w - conj wb) * (w - wc)

/-- The linear part: `(y_b - y_c) d_a + (y_a - y_c) d_b + (y_a + y_b) d_c`, `d_u = Re w - Re w_u`. -/
def rowL (w wa wb wc : ℂ) : ℝ :=
  (wb.im - wc.im) * (w.re - wa.re) + (wa.im - wc.im) * (w.re - wb.re) +
    (wa.im + wb.im) * (w.re - wc.re)

/-- The quadratic part. -/
def rowQ (w wa wb wc : ℂ) : ℝ :=
  wa.im * (w.re - wb.re) * (w.re - wc.re) + wb.im * (w.re - wa.re) * (w.re - wc.re) -
    wc.im * (w.re - wa.re) * (w.re - wb.re) - w.im ^ 2 * (wa.im + wb.im - wc.im) +
    wa.im * wb.im * wc.im

theorem rowE_eq (w wa wb wc : ℂ) :
    rowE w wa wb wc = ⟨2 * w.im * rowL w wa wb wc, -2 * rowQ w wa wb wc⟩ := by
  apply Complex.ext <;>
    simp only [rowE, rowL, rowQ, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] <;> ring

theorem rowE_eq_zero_iff {w wa wb wc : ℂ} (hw : w.im ≠ 0) :
    rowE w wa wb wc = 0 ↔ rowL w wa wb wc = 0 ∧ rowQ w wa wb wc = 0 := by
  rw [rowE_eq, Complex.ext_iff]
  simp only [Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hw), by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, mul_zero], by rw [h2, mul_zero]⟩

theorem rowE_swap (w wa wb wc : ℂ) : rowE w wa wb wc = rowE w wb wa wc := by
  simp only [rowE]; ring

/-! ### Patterns -/

/-- The configuration `w₀ = i`, `w₁ = x₁ + i y₁`, `w₂ = x₂ + i y₂`, `w₃ = v = x₃ + i y₃`. -/
def pts (x1 y1 x2 y2 x3 y3 : ℝ) : Fin 4 → ℂ
  | 0 => ⟨0, 1⟩
  | 1 => ⟨x1, y1⟩
  | 2 => ⟨x2, y2⟩
  | 3 => ⟨x3, y3⟩

/-- The two indices other than `m` and `c`, in increasing order. -/
def oth (m c : Fin 4) : Fin 4 × Fin 4 :=
  let l := ([0, 1, 2, 3] : List (Fin 4)).filter fun n => decide (n ≠ m) && decide (n ≠ c)
  (l.getD 0 0, l.getD 1 0)

/-- Row `m` with conjugated index `c`. -/
def Row (w : Fin 4 → ℂ) (m c : Fin 4) : Prop :=
  rowE (w m) (w (oth m c).1) (w (oth m c).2) (w c) = 0

/-- The system of pattern `(c₀, c₁, c₂)`. -/
def Sys (w : Fin 4 → ℂ) (c0 c1 c2 : Fin 4) : Prop := Row w 0 c0 ∧ Row w 1 c1 ∧ Row w 2 c2

/-- Admissible: all four points in the open upper half-plane and pairwise distinct. This is the
saturation by `h = y₁y₂y₃ ∏ |wᵢ - wⱼ|²` over the reals, with the note's normalization `y > 0`. -/
def Adm (w : Fin 4 → ℂ) : Prop := (∀ n, 0 < (w n).im) ∧ Function.Injective w

theorem Row_iff {w : Fin 4 → ℂ} (hw : ∀ n, 0 < (w n).im) (m c : Fin 4) :
    Row w m c ↔ rowL (w m) (w (oth m c).1) (w (oth m c).2) (w c) = 0 ∧
      rowQ (w m) (w (oth m c).1) (w (oth m c).2) (w c) = 0 :=
  rowE_eq_zero_iff (hw m).ne'

/-! ### The nearest-neighbour condition -/

/-- `|c(w, u)|² = |w - u|² / |w - ū|²`; it is `tanh²(ρ/2)` for the hyperbolic distance `ρ`. -/
def kap (w u : ℂ) : ℝ := Complex.normSq (w - u) / Complex.normSq (w - conj u)

theorem normSq_sub_conj_pos {w u : ℂ} (hw : 0 < w.im) (hu : 0 < u.im) :
    0 < Complex.normSq (w - conj u) := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  have := mul_pos (add_pos hw hu) (add_pos hw hu)
  nlinarith [mul_self_nonneg (w.re - u.re)]

theorem normSq_sub_lt {w u : ℂ} (hw : 0 < w.im) (hu : 0 < u.im) :
    Complex.normSq (w - u) < Complex.normSq (w - conj u) := by
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_pos hw hu]

theorem kap_symm (w u : ℂ) : kap w u = kap u w := by
  unfold kap
  congr 1
  · rw [← Complex.normSq_neg, neg_sub]
  · have : u - conj w = -conj (w - conj u) := by
      rw [map_sub, starRingEnd_self_apply, neg_sub]
    rw [this, Complex.normSq_neg, Complex.normSq_conj]

/-- **Nearest neighbour.** In a row, `|c(w, w_c)| < |c(w, w_a)|`. -/
theorem kap_lt {w wa wb wc : ℂ} (h : rowE w wa wb wc = 0) (hw : 0 < w.im) (ha : 0 < wa.im)
    (hb : 0 < wb.im) (hc : 0 < wc.im) (hne : w ≠ wa) : kap w wc < kap w wa := by
  have e : (w - wa) * (w - wb) * (w - conj wc) = (w - conj wa) * (w - conj wb) * (w - wc) :=
    sub_eq_zero.mp h
  have n := congrArg Complex.normSq e
  simp only [map_mul] at n
  have pa' := normSq_sub_conj_pos hw ha
  have pb' := normSq_sub_conj_pos hw hb
  have pc' := normSq_sub_conj_pos hw hc
  have pa : 0 < Complex.normSq (w - wa) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have lb := normSq_sub_lt hw hb
  unfold kap
  rw [div_lt_div_iff₀ pc' pa']
  have h1 : Complex.normSq (w - wa) * Complex.normSq (w - conj wc) * Complex.normSq (w - wb) <
      Complex.normSq (w - wa) * Complex.normSq (w - conj wc) * Complex.normSq (w - conj wb) :=
    mul_lt_mul_of_pos_left lb (mul_pos pa pc')
  have h2 : Complex.normSq (w - wc) * Complex.normSq (w - conj wa) *
      Complex.normSq (w - conj wb) =
      Complex.normSq (w - wa) * Complex.normSq (w - conj wc) * Complex.normSq (w - wb) := by
    linear_combination -n
  rw [← h2] at h1
  exact lt_of_mul_lt_mul_right h1 pb'.le

theorem oth01 : oth 0 1 = (2, 3) := rfl
theorem oth02 : oth 0 2 = (1, 3) := rfl
theorem oth10 : oth 1 0 = (2, 3) := rfl
theorem oth12 : oth 1 2 = (0, 3) := rfl
theorem oth20 : oth 2 0 = (1, 3) := rfl
theorem oth21 : oth 2 1 = (0, 3) := rfl
theorem oth13 : oth 1 3 = (0, 2) := rfl

/-- **Pattern `120` has no admissible solution.** Its rows form the cycle `0 → 1 → 2 → 0`. -/
theorem no_cycle_120 {w : Fin 4 → ℂ} (hA : Adm w) : ¬ Sys w 1 2 0 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy, hinj⟩ := hA
  rw [Row, oth01] at h0
  rw [Row, oth12] at h1
  rw [Row, oth20] at h2
  have a := kap_lt h0 (hy 0) (hy 2) (hy 3) (hy 1) (hinj.ne (by decide))
  have b := kap_lt h1 (hy 1) (hy 0) (hy 3) (hy 2) (hinj.ne (by decide))
  have c := kap_lt h2 (hy 2) (hy 1) (hy 3) (hy 0) (hinj.ne (by decide))
  rw [kap_symm (w 1) (w 0)] at b
  rw [kap_symm (w 2) (w 0), kap_symm (w 2) (w 1)] at c
  linarith

/-- **Pattern `201` has no admissible solution.** Its rows form the cycle `0 → 2 → 1 → 0`. -/
theorem no_cycle_201 {w : Fin 4 → ℂ} (hA : Adm w) : ¬ Sys w 2 0 1 := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨hy, hinj⟩ := hA
  rw [Row, oth02] at h0
  rw [Row, oth10] at h1
  rw [Row, oth21] at h2
  have a := kap_lt h0 (hy 0) (hy 1) (hy 3) (hy 2) (hinj.ne (by decide))
  have b := kap_lt h1 (hy 1) (hy 2) (hy 3) (hy 0) (hinj.ne (by decide))
  have c := kap_lt h2 (hy 2) (hy 0) (hy 3) (hy 1) (hinj.ne (by decide))
  rw [kap_symm (w 1) (w 0), kap_symm (w 1) (w 2)] at b
  rw [kap_symm (w 2) (w 0)] at c
  linarith

/-! ### Reflection -/

/-- The reflection `w ↦ -w̄` (the real map `t ↦ -t`). -/
def refl (w : Fin 4 → ℂ) : Fin 4 → ℂ := fun n => -conj (w n)

theorem rowE_refl (w wa wb wc : ℂ) :
    rowE (-conj w) (-conj wa) (-conj wb) (-conj wc) = -conj (rowE w wa wb wc) := by
  simp only [rowE, map_sub, map_mul, map_neg, starRingEnd_self_apply]; ring

theorem Sys_refl {w : Fin 4 → ℂ} {c0 c1 c2 : Fin 4} (h : Sys w c0 c1 c2) :
    Sys (refl w) c0 c1 c2 := by
  have row : ∀ m c, Row w m c → Row (refl w) m c := fun m c hr => by
    unfold Row at hr ⊢
    simp only [refl]
    rw [rowE_refl, hr, map_zero, neg_zero]
  exact ⟨row _ _ h.1, row _ _ h.2.1, row _ _ h.2.2⟩

theorem Adm_refl {w : Fin 4 → ℂ} (h : Adm w) : Adm (refl w) := by
  refine ⟨fun n => by simpa [refl] using h.1 n, fun i j e => h.2 ?_⟩
  have e' : conj (w i) = conj (w j) := by simpa [refl] using e
  exact (starRingEnd ℂ).injective e'

theorem refl_pts (x1 y1 x2 y2 x3 y3 : ℝ) :
    refl (pts x1 y1 x2 y2 x3 y3) = pts (-x1) y1 (-x2) y2 (-x3) y3 := by
  funext n
  fin_cases n <;> apply Complex.ext <;> simp [refl, pts]

/-! ### The configuration of Proposition 4 solves pattern `131` -/

open OMA.SemiMagicCubes.TwistedCubicProp4 in
/-- The configuration of `TwistedCubicProp4Grid`: `x₁ = x₃ = x`, `x₂ = 2x`, `y₂ = 1`,
`y₁ = (5+√13)/6`, `y₃ = (1+√13)/6`. -/
def P131 (s : ℝ) : Fin 4 → ℂ :=
  pts (s * xv) ((5 + Real.sqrt 13) / 6) (s * (2 * xv)) 1 (s * xv) ((1 + Real.sqrt 13) / 6)

open OMA.SemiMagicCubes.TwistedCubicProp4 in
theorem P131_one : P131 1 = fun n => ![w0c, w1c, w2c, vc] n := by
  funext n
  fin_cases n <;> simp [P131, pts, w0c, w1c, w2c, vc]

open OMA.SemiMagicCubes.TwistedCubicProp4 in
theorem P131_adm {s : ℝ} (hs : s = 1 ∨ s = -1) : Adm (P131 s) := by
  have hx := xv_pos
  have h13 : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 3 < Real.sqrt 13 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨fun n => ?_, fun i j e => ?_⟩
  · fin_cases n <;> simp [P131, pts] <;> positivity
  · have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (simp only [P131, pts] at h1 h2; first | done | nlinarith)

open OMA.SemiMagicCubes.TwistedCubicProp4 in
/-- **The Proposition 4 configuration solves pattern `131`.** -/
theorem sol131 : Sys (P131 1) 1 3 1 := by
  have hX : xv ^ 2 = (1 + Real.sqrt 13) / 2 := xv_sq
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hw : ∀ n, 0 < (P131 1 n).im := (P131_adm (Or.inl rfl)).1
  refine ⟨(Row_iff hw _ _).mpr ⟨?_, ?_⟩, (Row_iff hw _ _).mpr ⟨?_, ?_⟩,
    (Row_iff hw _ _).mpr ⟨?_, ?_⟩⟩ <;>
    simp only [oth01, oth13, oth21, P131, pts, rowL, rowQ, one_mul]
  · ring
  · linear_combination (-1 / 3 : ℝ) * hX + (1 / 36 : ℝ) * hs
  · ring
  · linear_combination ((1 / 6 : ℝ) + (1 / 6 : ℝ) * Real.sqrt 13) * hX +
      ((17 / 216 : ℝ) + (1 / 216 : ℝ) * Real.sqrt 13) * hs
  · ring
  · linear_combination (-1 / 3 : ℝ) * hX + (1 / 36 : ℝ) * hs

/-- The reflected configuration (`x = -xv`) also solves pattern `131`. -/
theorem sol131_neg : Sys (P131 (-1)) 1 3 1 := by
  have h := Sys_refl sol131
  have e : refl (P131 1) = P131 (-1) := by
    simp only [P131, refl_pts, one_mul, neg_mul]
  rwa [e] at h

end

end OMA.SemiMagicCubes.TwistedCubicProp3

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rowE_eq_zero_iff
open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms kap_lt
open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms no_cycle_120
open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms no_cycle_201
open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms Sys_refl
open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms P131_adm
open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms sol131
open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms sol131_neg
