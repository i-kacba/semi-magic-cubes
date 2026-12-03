import Mathlib
import WholeSquareShiftDisk

/-! Termwise primitives on the entire plus-infinity disk. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticLogSeries

open Filter IsUltrametricDist

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def radius (p : ℕ) [Fact p.Prime] : ℝ := ‖(p : ℚ_[p])‖

private theorem radius_pos : 0 < radius p := by
  apply norm_pos_iff.mpr
  exact_mod_cast hp.out.ne_zero

private theorem radius_lt : radius p < 1 := Padic.norm_p_lt_one

private theorem bound_sum {f : ℕ → ℚ_[p]} (hf : Summable f) {C : ℝ} (C0 : 0 ≤ C)
    (h : ∀ n, ‖f n‖ ≤ C) : ‖∑' n, f n‖ ≤ C :=
  le_of_tendsto' hf.hasSum.norm
    (fun s => norm_sum_le_of_forall_le_of_nonneg (s:=s) C0 (fun n _ => h n))

private theorem norm_sub_bound (x y : ℚ_[p]) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using Padic.nonarchimedean x (-y)

private theorem power_lip {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) :
    ‖x^m-y^m‖ ≤ ‖x-y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show x^(m+1)-y^(m+1)=x^m*(x-y)+(x^m-y^m)*y by ring]
    apply (Padic.nonarchimedean _ _).trans
    rw [max_le_iff, norm_mul, norm_mul]
    exact ⟨mul_le_of_le_one_left (norm_nonneg _) (by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx),
      mul_le_of_le_one_right (norm_nonneg _) hy |>.trans ih⟩

private theorem geom_summable {a : ℕ → ℚ_[p]} (ha : ∀ n, ‖a n‖ ≤ (radius p)^n)
    {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) (e : ℕ → ℕ) :
    Summable fun n => ‖a n * x^(e n)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) (summable_geometric_of_lt_one (radius_pos (p:=p)).le (radius_lt (p:=p)))
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (ha n)

noncomputable def evaluate (a : ℕ → ℚ_[p]) (x : ℚ_[p]) : ℚ_[p] :=
  ∑' n, a n * x^(3*n)

private theorem eval_lip {a : ℕ → ℚ_[p]} (ha : ∀ n, ‖a n‖ ≤ (radius p)^n)
    {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖evaluate a x-evaluate a y‖ ≤ radius p * ‖x-y‖ := by
  rw [evaluate, evaluate, ← (geom_summable ha hx (3*·)).of_norm.tsum_sub
    (geom_summable ha hy (3*·)).of_norm]
  refine bound_sum ((geom_summable ha hx (3*·)).of_norm.sub
    (geom_summable ha hy (3*·)).of_norm) (mul_nonneg radius_pos.le (norm_nonneg _)) ?_
  intro n
  cases n with
  | zero => simp [mul_nonneg radius_pos.le (norm_nonneg (x-y))]
  | succ n =>
    rw [← mul_sub, norm_mul]
    apply mul_le_mul ?_ (power_lip hx hy _) (norm_nonneg _) radius_pos.le
    exact (ha _).trans (by
      rw [pow_succ]
      exact mul_le_of_le_one_left radius_pos.le (pow_le_one₀ radius_pos.le radius_lt.le))

@[simp] private theorem evaluate_zero (a : ℕ → ℚ_[p]) : evaluate a 0 = a 0 := by
  rw [evaluate, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow (show 3*n≠0 by omega)]

private theorem eval_unit {a : ℕ → ℚ_[p]} (ha : ∀ n, ‖a n‖ ≤ (radius p)^n)
    (a0 : a 0 = 1) {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    ‖evaluate a x-1‖ ≤ radius p ∧ ‖evaluate a x‖ = 1 := by
  have d := (eval_lip ha hx (y:=0) (by simp)).trans
    (mul_le_of_le_one_right radius_pos.le (by simpa using hx))
  rw [evaluate_zero, a0] at d
  refine ⟨d, ?_⟩
  have eq := Padic.norm_eq_of_norm_sub_lt_right
    (z1:=evaluate a x) (z2:=1) (by simpa using d.trans_lt radius_lt)
  simpa using eq

private theorem scaled_norm {n j : ℕ} (np : 0<n) (jp : 0<j) (jb : j≤2) :
    ‖(p : ℚ_[p])^(3*n)/(↑(3*n+j) : ℚ_[p])‖ ≤ (radius p)^n := by
  have nn : (3*n+j) ≠ 0 := by omega
  have castn : ((3*n+j : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast nn
  have cost : padicValNat p (3*n+j) ≤ 2*n := by
    rw [← Nat.factorization_def _ hp.out]
    exact WholeSquareShiftDisk.coefficient_cost hp.out np jb
  rw [norm_div, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation castn,
    Padic.valuation_natCast, radius, Padic.norm_p,
    ← zpow_sub₀ (by exact_mod_cast hp.out.ne_zero : (p : ℝ) ≠ 0),
    inv_pow, ← zpow_natCast, ← zpow_neg,
    zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)]
  omega

/-- Coefficients of the normalized primitive evaluated at `s = p*x`. -/
noncomputable def primitiveCoeff (c : ℕ → ℤ_[p]) (j n : ℕ) : ℚ_[p] :=
  (j : ℚ_[p]) * (c n : ℚ_[p]) * ((p : ℚ_[p])^(3*n)/(↑(3*n+j) : ℚ_[p]))

private theorem primitive_zero (c : ℕ → ℤ_[p]) {j : ℕ} (jp : 0<j) :
    primitiveCoeff c j 0=(c 0 : ℚ_[p]) := by
  have jn : (j : ℚ_[p]) ≠ 0 := by exact_mod_cast jp.ne'
  simp only [primitiveCoeff, mul_zero, zero_add, pow_zero]
  field_simp [jn]

private theorem primitive_bound (c : ℕ → ℤ_[p]) {j : ℕ} (jp : 0<j) (jb : j≤2)
    (n : ℕ) : ‖primitiveCoeff c j n‖ ≤ (radius p)^n := by
  rcases n with _ | n
  · rw [primitive_zero c jp, pow_zero]
    exact PadicInt.norm_le_one _
  rw [primitiveCoeff, norm_mul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (scaled_norm (Nat.succ_pos _) jp jb)
  have jle : ‖(j:ℚ_[p])‖ ≤ 1 := by
    simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p:=p) (j : ℤ)
  exact (mul_le_of_le_one_left (norm_nonneg _) jle).trans (PadicInt.norm_le_one _)

/-- The normalized primitive: j=1 is A, j=2 is D. -/
noncomputable def normalized (c : ℕ → ℤ_[p]) (j : ℕ) (s : ℚ_[p]) : ℚ_[p] :=
  evaluate (primitiveCoeff c j) (s/(p : ℚ_[p]))

noncomputable def integral (c : ℕ → ℤ_[p]) (j : ℕ) (s : ℚ_[p]) : ℚ_[p] :=
  ∑' n, (c n : ℚ_[p])*s^(3*n+j)/(↑(3*n+j) : ℚ_[p])

private theorem p_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

private theorem scaled_mem {s : ℚ_[p]} (hs : ‖s‖ ≤ radius p) : ‖s/(p : ℚ_[p])‖ ≤ 1 := by
  rw [norm_div]
  exact (div_le_one radius_pos).mpr hs

/-- The open unit disk equals the radius-`1/p` closed disk. -/
theorem mem_disk (s : ℚ_[p]) : ‖s‖ < 1 ↔ ‖s‖ ≤ radius p := by
  simpa [radius] using Padic.norm_lt_pow_iff_norm_le_pow_sub_one (p:=p) s 0

theorem primitive_hasSum (c : ℕ → ℤ_[p]) {j : ℕ} (jp : 0<j) (jb : j≤2)
    {s : ℚ_[p]} (hs : ‖s‖ ≤ radius p) :
    HasSum (fun n => (c n : ℚ_[p])*s^(3*n+j)/(↑(3*n+j) : ℚ_[p]))
      (s^j/(j : ℚ_[p])*normalized c j s) := by
  have jn : (j : ℚ_[p]) ≠ 0 := by exact_mod_cast jp.ne'
  have h := (geom_summable (primitive_bound c jp jb) (scaled_mem hs) (3*·)).of_norm.hasSum
  change HasSum _ (s^j/(j : ℚ_[p])*evaluate (primitiveCoeff c j) (s/(p : ℚ_[p])))
  refine (h.mul_left (s^j/(j : ℚ_[p]))).congr_fun fun n => ?_
  rw [primitiveCoeff, div_pow, pow_add]
  field_simp [p_ne, pow_ne_zero _ p_ne, jn]

theorem normalized_unit (c : ℕ → ℤ_[p]) (hc : c 0=1) {j : ℕ} (jp : 0<j) (jb : j≤2)
    {s : ℚ_[p]} (hs : ‖s‖ ≤ radius p) :
    ‖normalized c j s-1‖ ≤ radius p ∧ ‖normalized c j s‖ = 1 :=
  eval_unit (primitive_bound c jp jb) (by rw [primitive_zero c jp, hc]; simp) (scaled_mem hs)

private theorem normalized_lip (c : ℕ → ℤ_[p]) {j : ℕ} (jp : 0<j) (jb : j≤2)
    {s t : ℚ_[p]} (hs : ‖s‖ ≤ radius p) (ht : ‖t‖ ≤ radius p) :
    ‖normalized c j s-normalized c j t‖ ≤ ‖s-t‖ := by
  apply (eval_lip (primitive_bound c jp jb) (scaled_mem hs) (scaled_mem ht)).trans
  rw [← sub_div, norm_div]
  change radius p * (‖s-t‖/radius p) ≤ _
  rw [mul_div_cancel₀ _ radius_pos.ne']

/-- The normalized direction extends to zero even though the raw ratio does not. -/
noncomputable def direction (c : ℕ → ℤ_[p]) (s : ℚ_[p]) : ℚ_[p] :=
  s * normalized c 2 s / normalized c 1 s

theorem direction_isometry (c : ℕ → ℤ_[p]) (hc : c 0=1) {s t : ℚ_[p]}
    (hs : ‖s‖ ≤ radius p) (ht : ‖t‖ ≤ radius p) :
    ‖direction c s-direction c t‖ = ‖s-t‖ := by
  let A := normalized c 1
  let D := normalized c 2
  have As : ‖A s‖ = 1 := (normalized_unit c hc (by decide) (by decide) hs).2
  have At : ‖A t‖ = 1 := (normalized_unit c hc (by decide) (by decide) ht).2
  have Ds : ‖D s‖ = 1 := (normalized_unit c hc (by decide) (by decide) hs).2
  have Dt : ‖D t‖ = 1 := (normalized_unit c hc (by decide) (by decide) ht).2
  have an : A s ≠ 0 := fun h => by simp [h] at As
  have bn : A t ≠ 0 := fun h => by simp [h] at At
  change ‖s * D s / A s - t * D t / A t‖ = _
  rw [div_sub_div _ _ an bn, norm_div, norm_mul (A s), As, At, mul_one, div_one]
  rw [show s*D s*A t-A s*(t*D t)=(s-t)*D s*A t+
    t*((D s-D t)*A t-D t*(A s-A t)) by ring]
  by_cases e : s=t
  · simp [e]
  have v : ‖(s-t)*D s*A t‖ = ‖s-t‖ := by simp only [norm_mul, Ds, At, mul_one]
  have bound : ‖(D s-D t)*A t-D t*(A s-A t)‖ ≤ ‖s-t‖ := by
    apply (norm_sub_bound _ _).trans
    rw [max_le_iff, norm_mul, norm_mul, At, Dt, mul_one, one_mul]
    exact ⟨normalized_lip c (by decide) (by decide) hs ht,
      normalized_lip c (by decide) (by decide) hs ht⟩
  have strict : ‖t*((D s-D t)*A t-D t*(A s-A t))‖ < ‖s-t‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr e)) (ht.trans_lt radius_lt))
  rw [Padic.add_eq_max_of_ne (by rw [v]; exact ne_of_gt strict), v, max_eq_left strict.le]

theorem direction_eq_ratio (c : ℕ → ℤ_[p]) (hc : c 0=1) {s : ℚ_[p]}
    (hs : ‖s‖ ≤ radius p) (sn : s ≠ 0) :
    direction c s = 2*integral c 2 s/integral c 1 s := by
  rw [integral, integral, (primitive_hasSum c (by decide) (by decide) hs).tsum_eq,
    (primitive_hasSum c (by decide) (by decide) hs).tsum_eq]
  have a : normalized c 1 s ≠ 0 := fun e => by
    have := (normalized_unit c hc (by decide : 0<1) (by decide) hs).2
    simp [e] at this
  unfold direction
  field_simp [sn,a]
  <;> ring

#print axioms mem_disk
#print axioms primitive_hasSum
#print axioms normalized_unit
#print axioms direction_isometry
#print axioms direction_eq_ratio

end OMA.SemiMagicCubes.WholeSquareSexticLogSeries
