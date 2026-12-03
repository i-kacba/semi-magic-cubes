import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! A finite square-scale convolution retaining both the reduced-twist cap
and the quadratic-field cap. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronFieldFibresAudit

open scoped BigOperators

private theorem inverse_square_block (M N : ℕ) (hm : 0 < M) {X : ℝ} (hx : 0 ≤ X) :
    (∑ i ∈ Finset.range N, X / ((M : ℝ) + (i : ℝ) + 1)^2) ≤
      X / (M : ℝ) - X / ((M : ℝ) + (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hmR : 0 < (M : ℝ) := by exact_mod_cast hm
    have step {a : ℝ} (ha : 0 < a) :
        X / (a + 1)^2 ≤ X / a - X / (a + 1) := by
      calc
        X / (a + 1)^2 ≤ X / (a * (a + 1)) := by
          apply div_le_div_of_nonneg_left hx (by positivity)
          nlinarith
        _ = X / a - X / (a + 1) := by
          have h : a + 1 ≠ 0 := by positivity
          field_simp
          ring
    have next := step (a := (M : ℝ) + (N : ℝ)) (by positivity)
    push_cast
    simp only [← add_assoc]
    linarith only [ih, next]

/-- Split the finite convolution at any positive integer threshold. -/
theorem capped_inverse_square_split (N M : ℕ) (hm : 0 < M) {X Y : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (∑ i ∈ Finset.range N, min Y (X / ((i : ℝ) + 1)^2)) ≤
      (M : ℝ) * Y + X / (M : ℝ) := by
  have front (k : ℕ) :
      (∑ i ∈ Finset.range k, min Y (X / ((i : ℝ) + 1)^2)) ≤ (k : ℝ) * Y := by
    calc
      _ ≤ ∑ _i ∈ Finset.range k, Y := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
      _ = _ := by simp
  by_cases short : N ≤ M
  · have le : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast short
    have term : 0 ≤ X / (M : ℝ) := div_nonneg hx (by positivity)
    linarith only [front N, mul_le_mul_of_nonneg_right le hy, term]
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt (lt_of_not_ge short))
    rw [Finset.sum_range_add]
    have tail : (∑ i ∈ Finset.range K, min Y (X / ((M + i : ℕ) + (1 : ℝ))^2)) ≤
        X / (M : ℝ) - X / ((M : ℝ) + (K : ℝ)) := by
      push_cast
      exact (Finset.sum_le_sum (fun _ _ => min_le_right _ _)).trans
        (inverse_square_block M K hm hx)
    have term : 0 ≤ X / ((M : ℝ) + (K : ℝ)) := div_nonneg hx (by positivity)
    linarith only [front M, tail, term]

/-- The ceiling of the square-root ratio gives a uniform three-times
geometric-mean bound on every finite cutoff of the convolution. -/
theorem capped_inverse_square_bound (N : ℕ) {X Y : ℝ} (hy : 0 < Y) (hyx : Y ≤ X) :
    (∑ i ∈ Finset.range N, min Y (X / ((i : ℝ) + 1)^2)) ≤ 3 * Real.sqrt (X * Y) := by
  have hx : 0 < X := hy.trans_le hyx
  let t := Real.sqrt (X / Y)
  let M := ⌈t⌉₊
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos hx hy)
  have tSq : t^2 = X / Y := Real.sq_sqrt (div_nonneg hx.le hy.le)
  have tOne : 1 ≤ t := by
    have quotient : 1 ≤ X / Y := (le_div_iff₀ hy).mpr (by simpa using hyx)
    by_contra! h
    nlinarith only [h, tSq, quotient, mul_pos ht (sub_pos.mpr h)]
  have fromCeil : t ≤ (M : ℝ) := Nat.le_ceil t
  have toCeil : (M : ℝ) < t + 1 := Nat.ceil_lt_add_one ht.le
  have hm : 0 < M := by exact_mod_cast ht.trans_le fromCeil
  have numerator : X / t = t * Y := by
    apply (div_eq_iff ht.ne').mpr
    calc
      X = t^2 * Y := by rw [tSq, div_mul_cancel₀ _ hy.ne']
      _ = (t * Y) * t := by ring
  have quotientBound : X / (M : ℝ) ≤ t * Y := by
    rw [← numerator]
    exact div_le_div_of_nonneg_left hx.le ht fromCeil
  have firstBound : (M : ℝ) * Y ≤ 2 * t * Y :=
    mul_le_mul_of_nonneg_right (by linarith only [toCeil, tOne]) hy.le
  have split := capped_inverse_square_split N M hm hx.le hy.le
  have square : (t * Y)^2 = X * Y := by
    rw [mul_pow, tSq]
    field_simp
  have root : Real.sqrt (X * Y) = t * Y := by
    rw [← square, Real.sqrt_sq (mul_nonneg ht.le hy.le)]
  rw [root]
  linarith only [split, firstBound, quotientBound]

/-- Once a first moment bounds each factorization slice, the two caps
transfer to the whole finite deterministic count. -/
theorem joint_cap_sum_bound (N : ℕ) (counts : ℕ → ℝ) {A X Y : ℝ}
    (ha : 0 ≤ A) (hy : 0 < Y) (hyx : Y ≤ X)
    (slice : ∀ i ∈ Finset.range N,
      counts i ≤ A * min Y (X / ((i : ℝ) + 1)^2)) :
    (∑ i ∈ Finset.range N, counts i) ≤ 3 * A * Real.sqrt (X * Y) := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, A * min Y (X / ((i : ℝ) + 1)^2) := Finset.sum_le_sum slice
    _ = A * ∑ i ∈ Finset.range N, min Y (X / ((i : ℝ) + 1)^2) := (Finset.mul_sum _ _ _).symm
    _ ≤ A * (3 * Real.sqrt (X * Y)) :=
      mul_le_mul_of_nonneg_left (capped_inverse_square_bound N hy hyx) ha
    _ = _ := by ring

#print axioms capped_inverse_square_split
#print axioms capped_inverse_square_bound
#print axioms joint_cap_sum_bound

end OMA.SemiMagicCubes.WholeSquareHeronFieldFibresAudit
