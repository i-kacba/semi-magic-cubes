import SixGapProduct
import ResearchClaims

/-!
# Real upper bound for the determinant of a sorted root grid

For every sorted integer root grid `g` (`ResearchClaims.SortedRootGrid`) with smallest root
`a = g 0 0`,

  `729 · a^15 · det (Matrix.of g) ≤ 62 · SixGaps.gapProduct g`   (`det_upper_int`).

Write the cubes as `g i j ^ 3 = A i + B j` with `A i = g i 0 ^ 3` and `B j = g 0 j ^ 3 - a ^ 3`,
so `g i j = f (A i + B j)` for `f s = s^(1/3)`. Newton divided differences along both axes
(`det_newton`) give `det g = Δ · det E`, where `Δ` is the product of the six gaps and
`E k l` is the mixed divided difference of orders `k, l` of `(u, v) ↦ f (u + v)`.

Each entry lies between the infimum and the supremum of `f^(k+l)` over `[a³, ∞)`, divided by
`k! l!` (`entry_bounds`). Only the mean value theorem is used, applied twice. The sharp
factor `1/2` at order two comes from the convexity of `h - (lo/2) t²` (`dd2_bounds`). The
derivatives `f^(n)(s) = P n · s^(1/3 - n)` have constant signs `+,+,-,+,-` and absolute
values decreasing in `s`. Bounding the three positive terms of the `3 × 3` expansion and
dropping the three negative ones gives `det E ≤ (40 + 20 + 2) / 729 · a^(-15)`.
-/

namespace OMA.SemiMagicCubes.RootDeterminantUpper

open ResearchClaims Set

/-! ## Derivatives of the real cube root -/

/-- Coefficient of the `n`-th derivative of `s ↦ s^(1/3)`. -/
noncomputable def P : ℕ → ℝ
  | 0 => 1
  | n + 1 => P n * (1 / 3 - n)

/-- `Φ n` is the `n`-th derivative of the real cube root on `(0, ∞)`. -/
noncomputable def Φ (n : ℕ) (s : ℝ) : ℝ := P n * s ^ ((1 : ℝ) / 3 - n)

lemma hasDerivAt_Φ (n : ℕ) {s : ℝ} (hs : 0 < s) : HasDerivAt (Φ n) (Φ (n + 1) s) s := by
  have h := (Real.hasDerivAt_rpow_const (x := s) (p := (1 : ℝ) / 3 - n)
    (Or.inl hs.ne')).const_mul (P n)
  have e : ((1 : ℝ) / 3 - ((n + 1 : ℕ) : ℝ)) = (1 / 3 - n) - 1 := by push_cast; ring
  refine h.congr_deriv ?_
  simp only [Φ, P, e]
  ring

/-- `(a³)^(1/3 - (k+1)) = 1 / a^(3k+2)`. -/
lemma cube_rpow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (a ^ 3) ^ ((1 : ℝ) / 3 - ((k + 1 : ℕ) : ℝ)) = (a ^ (3 * k + 2))⁻¹ := by
  rw [← Real.rpow_natCast a 3, ← Real.rpow_mul ha.le,
    show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3 - ((k + 1 : ℕ) : ℝ)) = -((3 * k + 2 : ℕ) : ℝ) by
      push_cast; ring,
    Real.rpow_neg ha.le, Real.rpow_natCast]

lemma cube_root_eq {x : ℝ} (hx : 0 < x) : Φ 0 (x ^ 3) = x := by
  simp only [Φ, P, Nat.cast_zero, sub_zero, one_mul]
  rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]
  norm_num

/-- On `[m, ∞)` with `m > 0` and `n ≥ 1`, `Φ n s = P n · t` with `0 < t ≤ m^(1/3 - n)`. -/
lemma Φ_scale {m s : ℝ} (hm : 0 < m) (hs : m ≤ s) (k : ℕ) :
    0 < s ^ ((1 : ℝ) / 3 - ((k + 1 : ℕ) : ℝ)) ∧
      s ^ ((1 : ℝ) / 3 - ((k + 1 : ℕ) : ℝ)) ≤ m ^ ((1 : ℝ) / 3 - ((k + 1 : ℕ) : ℝ)) := by
  refine ⟨Real.rpow_pos_of_pos (hm.trans_le hs) _, Real.rpow_le_rpow_of_nonpos hm hs ?_⟩
  push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-! ## Divided differences and the mean value theorem -/

noncomputable def dd1 (h : ℝ → ℝ) (x0 x1 : ℝ) : ℝ := (h x1 - h x0) / (x1 - x0)

noncomputable def dd2 (h : ℝ → ℝ) (x0 x1 x2 : ℝ) : ℝ := (dd1 h x1 x2 - dd1 h x0 x1) / (x2 - x0)

/-- Divided difference of order `k ≤ 2` at the nodes `x 0, …, x k`. -/
noncomputable def dd (k : Fin 3) (h : ℝ → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ![h (x 0), dd1 h (x 0) (x 1), dd2 h (x 0) (x 1) (x 2)] k

lemma dd1_bounds {h h' : ℝ → ℝ} {x0 x1 lo hi : ℝ} (h01 : x0 < x1)
    (hd : ∀ t ∈ Icc x0 x1, HasDerivAt h (h' t) t)
    (hb : ∀ t ∈ Icc x0 x1, lo ≤ h' t ∧ h' t ≤ hi) : lo ≤ dd1 h x0 x1 ∧ dd1 h x0 x1 ≤ hi := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope h h' h01
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  rw [dd1, ← hcd]
  exact hb c (Ioo_subset_Icc_self hc)

lemma dd2_nonneg {g g' g'' : ℝ → ℝ} {x0 x1 x2 : ℝ} (h01 : x0 < x1) (h12 : x1 < x2)
    (hd : ∀ t ∈ Icc x0 x2, HasDerivAt g (g' t) t)
    (hd' : ∀ t ∈ Icc x0 x2, HasDerivAt g' (g'' t) t)
    (hb : ∀ t ∈ Icc x0 x2, 0 ≤ g'' t) : 0 ≤ dd2 g x0 x1 x2 := by
  obtain ⟨c1, hc1, e1⟩ := exists_hasDerivAt_eq_slope g g' h01
    (fun t ht => (hd t ⟨ht.1, ht.2.trans h12.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨ht.1.le, (ht.2.trans h12).le⟩)
  obtain ⟨c2, hc2, e2⟩ := exists_hasDerivAt_eq_slope g g' h12
    (fun t ht => (hd t ⟨h01.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨(h01.trans ht.1).le, ht.2.le⟩)
  have hc12 : c1 < c2 := hc1.2.trans hc2.1
  obtain ⟨η, hη, e3⟩ := exists_hasDerivAt_eq_slope g' g'' hc12
    (fun t ht => (hd' t ⟨hc1.1.le.trans ht.1, ht.2.trans hc2.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => hd' t ⟨(hc1.1.trans ht.1).le, (ht.2.trans hc2.2).le⟩)
  have hmono : g' c1 ≤ g' c2 := by
    have h0 := hb η ⟨(hc1.1.trans hη.1).le, (hη.2.trans hc2.2).le⟩
    rw [e3] at h0
    have := mul_nonneg h0 (sub_pos.mpr hc12).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hc12).ne'] at this
    linarith
  unfold dd2 dd1
  rw [← e1, ← e2]
  exact div_nonneg (by linarith) (by linarith [h01, h12])

lemma dd2_bounds {h h' h'' : ℝ → ℝ} {x0 x1 x2 lo hi : ℝ} (h01 : x0 < x1) (h12 : x1 < x2)
    (hd : ∀ t ∈ Icc x0 x2, HasDerivAt h (h' t) t)
    (hd' : ∀ t ∈ Icc x0 x2, HasDerivAt h' (h'' t) t)
    (hb : ∀ t ∈ Icc x0 x2, lo ≤ h'' t ∧ h'' t ≤ hi) :
    lo / 2 ≤ dd2 h x0 x1 x2 ∧ dd2 h x0 x1 x2 ≤ hi / 2 := by
  have n1 := (sub_pos.mpr h01).ne'
  have n2 := (sub_pos.mpr h12).ne'
  have n3 := (sub_pos.mpr (h01.trans h12)).ne'
  have quad : ∀ (c : ℝ) (f : ℝ → ℝ),
      dd2 (fun t => f t - c * (t * t)) x0 x1 x2 = dd2 f x0 x1 x2 - c := by
    intro c f; simp only [dd2, dd1]; field_simp; ring
  have hneg : dd2 (fun t => -h t) x0 x1 x2 = -dd2 h x0 x1 x2 := by
    simp only [dd2, dd1]; field_simp; ring
  have sq : ∀ (c t : ℝ), HasDerivAt (fun x => c * (x * x)) (c * (2 * t)) t := fun c t =>
    (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul c).congr_deriv (by simp only [id]; ring)
  have lin : ∀ (c t : ℝ), HasDerivAt (fun x => c * x) c t := fun c t =>
    ((hasDerivAt_id t).const_mul c).congr_deriv (by simp)
  constructor
  · have := dd2_nonneg (g := fun t => h t - lo / 2 * (t * t)) (g' := fun t => h' t - lo * t)
      (g'' := fun t => h'' t - lo) h01 h12
      (fun t ht => ((hd t ht).sub (sq (lo / 2) t)).congr_deriv (by ring))
      (fun t ht => (hd' t ht).sub (lin lo t))
      (fun t ht => by linarith [(hb t ht).1])
    rw [quad] at this; linarith
  · have := dd2_nonneg (g := fun t => -h t - -(hi / 2) * (t * t))
      (g' := fun t => -h' t + hi * t) (g'' := fun t => -h'' t + hi) h01 h12
      (fun t ht => ((hd t ht).neg.sub (sq (-(hi / 2)) t)).congr_deriv (by ring))
      (fun t ht => (hd' t ht).neg.add (lin hi t))
      (fun t ht => by linarith [(hb t ht).2])
    rw [quad (-(hi / 2)) (fun t => -h t), hneg] at this; linarith

/-- `0!, 1!, 2!` as reals. -/
noncomputable def fct : Fin 3 → ℝ := ![1, 1, 2]

lemma fct_pos (l : Fin 3) : 0 < fct l := by fin_cases l <;> simp [fct]

/-! ## The mixed divided differences of `(u, v) ↦ f (u + v)` -/

/-- Divided difference of order `l` in the second summand of `Φ j`. -/
noncomputable def inner (l : Fin 3) (j : ℕ) (B : Fin 3 → ℝ) (u : ℝ) : ℝ :=
  dd l (fun v => Φ j (u + v)) B

lemma hasDerivAt_inner (l : Fin 3) (j : ℕ) (B : Fin 3 → ℝ) {u : ℝ} (hu : ∀ i, 0 < u + B i) :
    HasDerivAt (inner l j B) (inner l (j + 1) B u) u := by
  have hφ : ∀ i, HasDerivAt (fun u => Φ j (u + B i)) (Φ (j + 1) (u + B i)) u :=
    fun i => (hasDerivAt_Φ j (hu i)).comp_add_const u (B i)
  fin_cases l
  · exact hφ 0
  · exact ((hφ 1).sub (hφ 0)).div_const (B 1 - B 0)
  · exact ((((hφ 2).sub (hφ 1)).div_const (B 2 - B 1)).sub
      (((hφ 1).sub (hφ 0)).div_const (B 1 - B 0))).div_const (B 2 - B 0)

lemma inner_bounds (l : Fin 3) (j : ℕ) {B : Fin 3 → ℝ} (hB01 : B 0 < B 1) (hB12 : B 1 < B 2)
    {u lo hi : ℝ} (hpos : 0 < u + B 0)
    (hb : ∀ v ∈ Icc (B 0) (B 2), lo ≤ Φ (j + (l : ℕ)) (u + v) ∧ Φ (j + (l : ℕ)) (u + v) ≤ hi) :
    lo / fct l ≤ inner l j B u ∧ inner l j B u ≤ hi / fct l := by
  have pos : ∀ v ∈ Icc (B 0) (B 2), 0 < u + v := fun v hv => by linarith [hv.1]
  have der : ∀ i : ℕ, ∀ v ∈ Icc (B 0) (B 2),
      HasDerivAt (fun v => Φ (j + i) (u + v)) (Φ (j + i + 1) (u + v)) v :=
    fun i v hv => (hasDerivAt_Φ (j + i) (pos v hv)).comp_const_add u v
  fin_cases l
  · simpa [inner, dd, fct] using hb (B 0) ⟨le_rfl, (hB01.trans hB12).le⟩
  · have := dd1_bounds (h := fun v => Φ j (u + v)) (h' := fun v => Φ (j + 1) (u + v))
      (lo := lo) (hi := hi) hB01
      (fun t ht => by simpa using der 0 t ⟨ht.1, ht.2.trans hB12.le⟩)
      (fun t ht => hb t ⟨ht.1, ht.2.trans hB12.le⟩)
    simpa [inner, dd, fct] using this
  · have := dd2_bounds (h := fun v => Φ j (u + v)) (h' := fun v => Φ (j + 1) (u + v))
      (h'' := fun v => Φ (j + 2) (u + v)) (lo := lo) (hi := hi) hB01 hB12
      (fun t ht => by simpa using der 0 t ht) (fun t ht => by simpa using der 1 t ht)
      (fun t ht => hb t ht)
    simpa [inner, dd, fct] using this

/-- The Newton entry of orders `k, l`. -/
noncomputable def E (A B : Fin 3 → ℝ) (k l : Fin 3) : ℝ := dd k (inner l 0 B) A

lemma posu {A B : Fin 3 → ℝ} (hB01 : B 0 < B 1) (hB12 : B 1 < B 2) (hm : 0 < A 0 + B 0) :
    ∀ t ∈ Icc (A 0) (A 2), ∀ i, 0 < t + B i := fun t ht i => by
  have : B 0 ≤ B i := by
    fin_cases i
    · exact le_rfl
    · exact hB01.le
    · exact (hB01.trans hB12).le
  linarith [ht.1]

lemma inner_on {A B : Fin 3 → ℝ} (l : Fin 3) (j : ℕ) (hB01 : B 0 < B 1) (hB12 : B 1 < B 2)
    (hm : 0 < A 0 + B 0) {lo hi : ℝ}
    (hb : ∀ s, A 0 + B 0 ≤ s → lo ≤ Φ (j + (l : ℕ)) s ∧ Φ (j + (l : ℕ)) s ≤ hi) :
    ∀ t ∈ Icc (A 0) (A 2), lo / fct l ≤ inner l j B t ∧ inner l j B t ≤ hi / fct l :=
  fun t ht => inner_bounds l j hB01 hB12 (posu hB01 hB12 hm t ht 0)
    fun v hv => hb _ (by linarith [ht.1, hv.1])

/-- Entries of row order 0. -/
lemma entry_bounds0 (l : Fin 3) {A B : Fin 3 → ℝ} (hA01 : A 0 < A 1) (hA12 : A 1 < A 2)
    (hB01 : B 0 < B 1) (hB12 : B 1 < B 2) (hm : 0 < A 0 + B 0) {lo hi : ℝ}
    (hb : ∀ s, A 0 + B 0 ≤ s → lo ≤ Φ (0 + (l : ℕ)) s ∧ Φ (0 + (l : ℕ)) s ≤ hi) :
    lo / fct l ≤ E A B 0 l ∧ E A B 0 l ≤ hi / fct l := by
  have := inner_on l 0 hB01 hB12 hm hb (A 0) ⟨le_rfl, (hA01.trans hA12).le⟩
  simpa [E, dd] using this

/-- Entries of row order 1. -/
lemma entry_bounds1 (l : Fin 3) {A B : Fin 3 → ℝ} (hA01 : A 0 < A 1) (hA12 : A 1 < A 2)
    (hB01 : B 0 < B 1) (hB12 : B 1 < B 2) (hm : 0 < A 0 + B 0) {lo hi : ℝ}
    (hb : ∀ s, A 0 + B 0 ≤ s → lo ≤ Φ (1 + (l : ℕ)) s ∧ Φ (1 + (l : ℕ)) s ≤ hi) :
    lo / fct l ≤ E A B 1 l ∧ E A B 1 l ≤ hi / fct l := by
  have := dd1_bounds (h := inner l 0 B) (h' := inner l 1 B) hA01
    (fun t ht => hasDerivAt_inner l 0 B (posu hB01 hB12 hm t ⟨ht.1, ht.2.trans hA12.le⟩))
    (fun t ht => inner_on l 1 hB01 hB12 hm hb t ⟨ht.1, ht.2.trans hA12.le⟩)
  simpa [E, dd] using this

/-- Entries of row order 2. -/
lemma entry_bounds2 (l : Fin 3) {A B : Fin 3 → ℝ} (hA01 : A 0 < A 1) (hA12 : A 1 < A 2)
    (hB01 : B 0 < B 1) (hB12 : B 1 < B 2) (hm : 0 < A 0 + B 0) {lo hi : ℝ}
    (hb : ∀ s, A 0 + B 0 ≤ s → lo ≤ Φ (2 + (l : ℕ)) s ∧ Φ (2 + (l : ℕ)) s ≤ hi) :
    lo / fct l / 2 ≤ E A B 2 l ∧ E A B 2 l ≤ hi / fct l / 2 := by
  have := dd2_bounds (h := inner l 0 B) (h' := inner l 1 B) (h'' := inner l 2 B) hA01 hA12
    (fun t ht => hasDerivAt_inner l 0 B (posu hB01 hB12 hm t ht))
    (fun t ht => hasDerivAt_inner l 1 B (posu hB01 hB12 hm t ht))
    (fun t ht => inner_on l 2 hB01 hB12 hm hb t ht)
  simpa [E, dd] using this

/-- The determinant estimate for a `3 × 3` matrix with the sign pattern and entry bounds of the
Newton matrix: only the three positive terms are bounded. -/
lemma det_le_of_bounds {a b1 b2 b4 x01 x10 x02 x20 x11 x12 x21 x22 : ℝ} (ha : 0 < a)
    (pb1 : 0 < b1) (pb2 : 0 < b2)
    (l01 : 0 ≤ x01) (u01 : x01 ≤ 1 / 3 * b1) (l10 : 0 ≤ x10) (u10 : x10 ≤ 1 / 3 * b1)
    (l02 : -(1 / 9 * b2) ≤ x02) (u02 : x02 ≤ 0) (l20 : -(1 / 9 * b2) ≤ x20) (u20 : x20 ≤ 0)
    (l11 : -(2 / 9 * b2) ≤ x11) (u11 : x11 ≤ 0) (l12 : 0 ≤ x12) (l21 : 0 ≤ x21)
    (l22 : -(20 / 81 * b4) ≤ x22) (u22 : x22 ≤ 0)
    (h2 : a * b2 * b4 = b1 * b1 * b4) (h3 : a * b2 * b4 = b2 * b2 * b2) :
    a * x11 * x22 - a * x12 * x21 - x01 * x10 * x22 + x01 * x12 * x20 + x02 * x10 * x21 -
      x02 * x11 * x20 ≤ 62 / 729 * (a * b2 * b4) := by
  have T1 : a * x11 * x22 ≤ 40 / 729 * (a * b2 * b4) := by
    have h1 : (-x11) * (-x22) ≤ (2 / 9 * b2) * (20 / 81 * b4) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have := mul_le_mul_of_nonneg_left h1 ha.le
    nlinarith
  have T2 : 0 ≤ a * x12 * x21 := by positivity
  have T3 : -(x01 * x10 * x22) ≤ 20 / 729 * (b1 * b1 * b4) := by
    have h1 : x01 * x10 ≤ (1 / 3 * b1) * (1 / 3 * b1) := mul_le_mul u01 u10 l10 (by positivity)
    have := mul_le_mul h1 (show -x22 ≤ 20 / 81 * b4 by linarith) (by linarith) (by positivity)
    nlinarith
  have T4 : x01 * x12 * x20 ≤ 0 := by
    have := mul_nonneg (mul_nonneg l01 l12) (show 0 ≤ -x20 by linarith); nlinarith
  have T5 : x02 * x10 * x21 ≤ 0 := by
    have := mul_nonneg (mul_nonneg (show 0 ≤ -x02 by linarith) l10) l21; nlinarith
  have T6 : -(x02 * x11 * x20) ≤ 2 / 729 * (b2 * b2 * b2) := by
    have h1 : (-x02) * (-x11) ≤ (1 / 9 * b2) * (2 / 9 * b2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have := mul_le_mul h1 (show -x20 ≤ 1 / 9 * b2 by linarith) (by linarith) (by positivity)
    nlinarith
  linarith

/-! ## The Newton factorization -/

/-- Row and column Newton replacements divide the determinant by the six gaps. -/
theorem det_newton (A B : Fin 3 → ℝ) (hA01 : A 0 ≠ A 1) (hA02 : A 0 ≠ A 2) (hA12 : A 1 ≠ A 2)
    (hB01 : B 0 ≠ B 1) (hB02 : B 0 ≠ B 2) (hB12 : B 1 ≠ B 2) :
    (Matrix.of fun i j => Φ 0 (A i + B j)).det =
      ((A 1 - A 0) * (A 2 - A 0) * (A 2 - A 1)) * ((B 1 - B 0) * (B 2 - B 0) * (B 2 - B 1)) *
        (Matrix.of (E A B)).det := by
  have a1 : A 1 - A 0 ≠ 0 := sub_ne_zero.mpr hA01.symm
  have a2 : A 2 - A 0 ≠ 0 := sub_ne_zero.mpr hA02.symm
  have a3 : A 2 - A 1 ≠ 0 := sub_ne_zero.mpr hA12.symm
  have b1 : B 1 - B 0 ≠ 0 := sub_ne_zero.mpr hB01.symm
  have b2 : B 2 - B 0 ≠ 0 := sub_ne_zero.mpr hB02.symm
  have b3 : B 2 - B 1 ≠ 0 := sub_ne_zero.mpr hB12.symm
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, E, dd, inner, dd1, dd2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-! ## The bound -/

lemma P_values : P 1 = 1 / 3 ∧ P 2 = -2 / 9 ∧ P 3 = 10 / 27 ∧ P 4 = -80 / 81 := by
  simp only [P]; norm_num

/-- Real version: `729 · a^15 · det ≤ 62 · Δ` for a positive sorted real root grid. -/
theorem det_upper_real {g : Grid ℝ} (hg : SortedRootGrid g) :
    729 * g 0 0 ^ 15 * (Matrix.of g).det ≤
      62 * (((g 1 0 ^ 3 - g 0 0 ^ 3) * (g 2 0 ^ 3 - g 0 0 ^ 3) * (g 2 0 ^ 3 - g 1 0 ^ 3)) *
        ((g 0 1 ^ 3 - g 0 0 ^ 3) * (g 0 2 ^ 3 - g 0 0 ^ 3) * (g 0 2 ^ 3 - g 0 1 ^ 3))) := by
  have ha : 0 < g 0 0 := hg.2.1 0 0
  obtain ⟨A, hA⟩ : ∃ A : Fin 3 → ℝ, A = fun i => g i 0 ^ 3 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → ℝ, B = fun j => g 0 j ^ 3 - g 0 0 ^ 3 := ⟨_, rfl⟩
  have cube := (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun z : ℝ => z ^ 3))
  have hA01 : A 0 < A 1 := by rw [hA]; exact cube (hg.2.2.2.1 0 (by decide : (0 : Fin 3) < 1))
  have hA12 : A 1 < A 2 := by rw [hA]; exact cube (hg.2.2.2.1 0 (by decide : (1 : Fin 3) < 2))
  have hB01 : B 0 < B 1 := by
    have := cube (hg.2.2.1 0 (by decide : (0 : Fin 3) < 1)); rw [hB]; simp only; linarith
  have hB12 : B 1 < B 2 := by
    have := cube (hg.2.2.1 0 (by decide : (1 : Fin 3) < 2)); rw [hB]; simp only; linarith
  have hm : A 0 + B 0 = g 0 0 ^ 3 := by rw [hA, hB]; ring
  have hm0 : 0 < A 0 + B 0 := by rw [hm]; positivity
  have hcell : ∀ i j, g i j = Φ 0 (A i + B j) := by
    intro i j
    have e : A i + B j = g i j ^ 3 := by rw [hA, hB]; simp only; linarith [hg.2.2.2.2 i j]
    rw [e, cube_root_eq (hg.2.1 i j)]
  have hdet : (Matrix.of g).det = (Matrix.of fun i j => Φ 0 (A i + B j)).det := by
    congr 1; ext i j; exact hcell i j
  have hgaps : ((A 1 - A 0) * (A 2 - A 0) * (A 2 - A 1)) * ((B 1 - B 0) * (B 2 - B 0) * (B 2 - B 1)) =
      ((g 1 0 ^ 3 - g 0 0 ^ 3) * (g 2 0 ^ 3 - g 0 0 ^ 3) * (g 2 0 ^ 3 - g 1 0 ^ 3)) *
        ((g 0 1 ^ 3 - g 0 0 ^ 3) * (g 0 2 ^ 3 - g 0 0 ^ 3) * (g 0 2 ^ 3 - g 0 1 ^ 3)) := by
    rw [hA, hB]; ring
  rw [hdet, det_newton A B hA01.ne (hA01.trans hA12).ne hA12.ne hB01.ne (hB01.trans hB12).ne
    hB12.ne, ← hgaps]
  -- scales `b n = (a^(3n-1))⁻¹ = (a³)^(1/3 - n)`
  have β : ∀ k : ℕ, ∀ s, A 0 + B 0 ≤ s →
      0 < s ^ ((1 : ℝ) / 3 - ((k + 1 : ℕ) : ℝ)) ∧
        s ^ ((1 : ℝ) / 3 - ((k + 1 : ℕ) : ℝ)) ≤ (g 0 0 ^ (3 * k + 2))⁻¹ := by
    intro k s hs
    have := Φ_scale hm0 hs k
    rw [hm, cube_rpow ha] at this
    exact this
  obtain ⟨P1, P2, P3, P4⟩ := P_values
  have Φpos : ∀ (m k : ℕ) (c : ℝ), m = k + 1 → P m = c → 0 ≤ c → ∀ s, A 0 + B 0 ≤ s →
      0 ≤ Φ m s ∧ Φ m s ≤ c * (g 0 0 ^ (3 * k + 2))⁻¹ := by
    intro m k c hmk hc hc0 s hs
    subst hmk
    obtain ⟨h1, h2⟩ := β k s hs
    simp only [Φ, hc]
    exact ⟨mul_nonneg hc0 h1.le, mul_le_mul_of_nonneg_left h2 hc0⟩
  have Φneg : ∀ (m k : ℕ) (c : ℝ), m = k + 1 → P m = -c → 0 ≤ c → ∀ s, A 0 + B 0 ≤ s →
      -(c * (g 0 0 ^ (3 * k + 2))⁻¹) ≤ Φ m s ∧ Φ m s ≤ 0 := by
    intro m k c hmk hc hc0 s hs
    subst hmk
    obtain ⟨h1, h2⟩ := β k s hs
    simp only [Φ, hc]
    constructor <;> nlinarith
  have f0 : fct 0 = 1 := rfl
  have f1 : fct 1 = 1 := rfl
  have f2 : fct 2 = 2 := rfl
  have e00 : E A B 0 0 = g 0 0 := by
    simp only [E, dd, inner, Matrix.cons_val_zero]
    rw [hm, cube_root_eq ha]
  have e01 := entry_bounds0 1 hA01 hA12 hB01 hB12 hm0 (Φpos 1 0 _ rfl P1 (by norm_num))
  have e10 := entry_bounds1 0 hA01 hA12 hB01 hB12 hm0 (Φpos 1 0 _ rfl P1 (by norm_num))
  have e02 := entry_bounds0 2 hA01 hA12 hB01 hB12 hm0
    (Φneg 2 1 (2 / 9) rfl (by rw [P2]; norm_num) (by norm_num))
  have e20 := entry_bounds2 0 hA01 hA12 hB01 hB12 hm0
    (Φneg 2 1 (2 / 9) rfl (by rw [P2]; norm_num) (by norm_num))
  have e11 := entry_bounds1 1 hA01 hA12 hB01 hB12 hm0
    (Φneg 2 1 (2 / 9) rfl (by rw [P2]; norm_num) (by norm_num))
  have e12 := entry_bounds1 2 hA01 hA12 hB01 hB12 hm0 (Φpos 3 2 _ rfl P3 (by norm_num))
  have e21 := entry_bounds2 1 hA01 hA12 hB01 hB12 hm0 (Φpos 3 2 _ rfl P3 (by norm_num))
  have e22 := entry_bounds2 2 hA01 hA12 hB01 hB12 hm0
    (Φneg 4 3 (80 / 81) rfl (by rw [P4]; norm_num) (by norm_num))
  rw [f0, f1, f2] at *
  have hdetE : (Matrix.of (E A B)).det ≤ 62 / 729 * (g 0 0 * (g 0 0 ^ 5)⁻¹ * (g 0 0 ^ 11)⁻¹) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, e00]
    norm_num at e01 e10 e02 e20 e11 e12 e21 e22
    refine det_le_of_bounds ha (b1 := (g 0 0 ^ 2)⁻¹) (by positivity) (by positivity) e01.1 (by linarith [e01.2]) e10.1 (by linarith [e10.2])
      (by linarith [e02.1]) e02.2 (by linarith [e20.1]) e20.2 (by linarith [e11.1]) e11.2
      e12.1 (by linarith [e21.1]) (by linarith [e22.1]) e22.2 (by field_simp) (by field_simp)
  have hΔ : 0 < ((A 1 - A 0) * (A 2 - A 0) * (A 2 - A 1)) *
      ((B 1 - B 0) * (B 2 - B 0) * (B 2 - B 1)) := by
    have := sub_pos.mpr hA01; have := sub_pos.mpr hA12; have := sub_pos.mpr (hA01.trans hA12)
    have := sub_pos.mpr hB01; have := sub_pos.mpr hB12; have := sub_pos.mpr (hB01.trans hB12)
    positivity
  have key := mul_le_mul_of_nonneg_left hdetE hΔ.le
  have ha15 : g 0 0 * (g 0 0 ^ 5)⁻¹ * (g 0 0 ^ 11)⁻¹ * g 0 0 ^ 15 = 1 := by field_simp
  have := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 729 * g 0 0 ^ 15 by positivity)
  calc 729 * g 0 0 ^ 15 * (((A 1 - A 0) * (A 2 - A 0) * (A 2 - A 1)) *
          ((B 1 - B 0) * (B 2 - B 0) * (B 2 - B 1)) * (Matrix.of (E A B)).det)
        = 729 * g 0 0 ^ 15 * ((((A 1 - A 0) * (A 2 - A 0) * (A 2 - A 1)) *
          ((B 1 - B 0) * (B 2 - B 0) * (B 2 - B 1))) * (Matrix.of (E A B)).det) := by ring
    _ ≤ _ := this
    _ = 62 * (((A 1 - A 0) * (A 2 - A 0) * (A 2 - A 1)) *
          ((B 1 - B 0) * (B 2 - B 0) * (B 2 - B 1))) := by
        linear_combination (62 * (((A 1 - A 0) * (A 2 - A 0) * (A 2 - A 1)) *
          ((B 1 - B 0) * (B 2 - B 0) * (B 2 - B 1)))) * ha15

/-- **Integer version.** `729 · a^15 · det ≤ 62 · SixGaps.gapProduct g` for every sorted
integer root grid, `a = g 0 0`. -/
theorem det_upper_int {g : Grid ℤ} (hg : SortedRootGrid g) :
    729 * g 0 0 ^ 15 * (Matrix.of g).det ≤ 62 * SixGaps.gapProduct g := by
  let f : Grid ℝ := fun i j => g i j
  have hf : SortedRootGrid f := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i k j l e
      apply hg.1
      change (g i j : ℝ) = g k l at e
      exact_mod_cast e
    · intro i j; dsimp [f]; exact_mod_cast hg.2.1 i j
    · intro i j k h; dsimp [f]; exact_mod_cast hg.2.2.1 i h
    · intro j i k h; dsimp [f]; exact_mod_cast hg.2.2.2.1 j h
    · intro i j; dsimp [f]; exact_mod_cast hg.2.2.2.2 i j
  have h := det_upper_real hf
  rw [Matrix.det_fin_three (Matrix.of f)] at h
  rw [Matrix.det_fin_three (Matrix.of g)]
  unfold SixGaps.gapProduct SixGaps.gap SixGaps.transpose
  simp only [Fin.prod_univ_three, indexPair, Matrix.of_apply, f, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h ⊢
  exact_mod_cast h

end OMA.SemiMagicCubes.RootDeterminantUpper

#print axioms OMA.SemiMagicCubes.RootDeterminantUpper.det_newton
#print axioms OMA.SemiMagicCubes.RootDeterminantUpper.entry_bounds0
#print axioms OMA.SemiMagicCubes.RootDeterminantUpper.entry_bounds1
#print axioms OMA.SemiMagicCubes.RootDeterminantUpper.entry_bounds2
#print axioms OMA.SemiMagicCubes.RootDeterminantUpper.det_le_of_bounds
#print axioms OMA.SemiMagicCubes.RootDeterminantUpper.det_upper_real
#print axioms OMA.SemiMagicCubes.RootDeterminantUpper.det_upper_int
