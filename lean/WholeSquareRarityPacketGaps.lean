import WholeSquareRarityCornerProduct
import WholeSquareRarityResidualShapes

/-! Paired small gaps of the physical Heron packets. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityPacketGaps

open WholeSquareUnitaryCubes (I first second)
open WholeSquareRarityCornerProduct (Physical root_square_lt_product)

theorem crossed_factors {R : Type*} [CommRing R] (x y z w : R) :
    (x*z-y*w)+(x*y-z*w) = (x-w)*(y+z) ∧
    (x*z-y*w)-(x*y-z*w) = (z-y)*(x+w) := by
  constructor <;> ring

theorem max_abs_crossed (x y z w : ℝ) :
    2 * max |x*z-y*w| |x*y-z*w| = |(x-w)*(y+z)| + |(z-y)*(x+w)| := by
  obtain ⟨hp, hm⟩ := crossed_factors x y z w
  rw [← hp, ← hm]
  generalize x*z-y*w = a
  generalize x*y-z*w = b
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h]
    have a1 : -|b| ≤ a := (neg_le_neg h).trans (neg_abs_le a)
    have a2 : a ≤ |b| := (le_abs_self a).trans h
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb] at a1 a2 ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ a+b), abs_of_nonpos (by linarith : a-b ≤ 0)]
      ring
    · rw [abs_of_nonpos hb] at a1 a2 ⊢
      rw [abs_of_nonpos (by linarith : a+b ≤ 0), abs_of_nonneg (by linarith : 0 ≤ a-b)]
      ring
  · rw [max_eq_left h]
    have b1 : -|a| ≤ b := (neg_le_neg h).trans (neg_abs_le b)
    have b2 : b ≤ |a| := (le_abs_self b).trans h
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha] at b1 b2 ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ a+b), abs_of_nonneg (by linarith : 0 ≤ a-b)]
      ring
    · rw [abs_of_nonpos ha] at b1 b2 ⊢
      rw [abs_of_nonpos (by linarith : a+b ≤ 0), abs_of_nonpos (by linarith : a-b ≤ 0)]
      ring

theorem both_small_iff (x y z w t : ℝ) (ha : 0 ≤ x+w) (hb : 0 ≤ y+z) :
    (|x*z-y*w| ≤ t ∧ |x*y-z*w| ≤ t) ↔
      |x-w| * (y+z) + |z-y| * (x+w) ≤ 2*t := by
  rw [← max_le_iff, ← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
  rw [max_abs_crossed, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

theorem crossed_product_le (x y z w : ℝ) (ha : 0 ≤ x+w) (hb : 0 ≤ y+z) :
    (x+w)*(y+z)*(|x-w| * |z-y|) ≤ (max |x*z-y*w| |x*y-z*w|)^2 := by
  have h := max_abs_crossed x y z w
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
  have e : 4*((x+w)*(y+z)*(|x-w| * |z-y|)) ≤
      (|x-w| * (y+z) + |z-y| * (x+w))^2 := by
    nlinarith only [sq_nonneg (|x-w| * (y+z) - |z-y| * (x+w))]
  rw [← h] at e
  nlinarith only [e]

theorem integer_pair_gate {x y z w m t : ℝ} (ha : 0 ≤ x+w) (hb : 0 ≤ y+z)
    (lower : 27*m^5 ≤ |x-w| * |z-y|)
    (hx : |x*z-y*w| ≤ t) (hy : |x*y-z*w| ≤ t) :
    27*(x+w)*(y+z)*m^5 ≤ t^2 := by
  calc
    27*(x+w)*(y+z)*m^5 = (x+w)*(y+z)*(27*m^5) := by ring
    _ ≤ (x+w)*(y+z)*(|x-w| * |z-y|) :=
      mul_le_mul_of_nonneg_left lower (mul_nonneg ha hb)
    _ ≤ (max |x*z-y*w| |x*y-z*w|)^2 := crossed_product_le x y z w ha hb
    _ ≤ t^2 := pow_le_pow_left₀ (abs_nonneg _ |>.trans (le_max_left _ _))
      (max_le hx hy) 2

theorem additive_rectangle_gate {x y z w t : ℝ}
    {q : WholeSquareLocalGapContent.Corners}
    (h : q.additive) (ha : 0 < q.a)
    (ab : q.a < q.b) (ac : q.a < q.c) (bd : q.b < q.d) (cd : q.c < q.d)
    (ha' : 0 ≤ x+w) (hb' : 0 ≤ y+z)
    (align : |x-w| * |z-y| = (q.horizontal : ℝ) * (q.vertical : ℝ))
    (hw : |x*z-y*w| ≤ t) (hv : |x*y-z*w| ≤ t) :
    27*(x+w)*(y+z)*(q.a : ℝ)^5 ≤ t^2 := by
  have floor := WholeSquareRarityResidualShapes.rectangle_gap_floor h ha ab ac bd cd
  apply integer_pair_gate ha' hb' _ hw hv
  rw [align]
  exact_mod_cast floor

/-- Equal products identify the two axial cube classes after forgetting sign. -/
theorem zero_gap_cross_class {R : Type*} [CommRing R] {x y z w : R}
    (h : x*z = y*w) :
    z^3*(x^3-w^3) = w^3*(y^3-z^3) := by
  calc
    z^3*(x^3-w^3) = (x*z)^3-(w*z)^3 := by ring
    _ = (y*w)^3-(w*z)^3 := by rw [h]
    _ = w^3*(y^3-z^3) := by ring

def rowIndex (i j : I) : I := 1-i-j
def colIndex (i j : I) : I := j-i

private def remaining (omitted a b : I) : Prop :=
  a ≠ b ∧ a ≠ omitted ∧ b ≠ omitted

/-- The two axial gaps are those of the rectangle omitting the additive
image of the complementary original cell. -/
theorem opposite_alignment :
    ∀ i j k l : I, i ≠ k → j ≠ l →
      let r := rowIndex (0-i-k) (0-j-l)
      let c := colIndex (0-i-k) (0-j-l)
      (rowIndex i j = r ∧ rowIndex k l = r ∧ colIndex i l = c ∧ colIndex k j = c ∧
        remaining c (colIndex i j) (colIndex k l) ∧ remaining r (rowIndex i l) (rowIndex k j)) ∨
      (colIndex i j = c ∧ colIndex k l = c ∧ rowIndex i l = r ∧ rowIndex k j = r ∧
        remaining r (rowIndex i j) (rowIndex k l) ∧ remaining c (colIndex i l) (colIndex k j)) := by
  unfold remaining
  decide +kernel

theorem fixed_slice_width {a b d d' e t : ℝ} (hb : 1/2 ≤ b)
    (h : |(b*d+a*e)/2| ≤ t) (h' : |(b*d'+a*e)/2| ≤ t) :
    |d-d'| ≤ 8*t := by
  have hs : b*|d-d'| ≤ 4*t := by
    have h₀ : 0 ≤ b := by linarith
    rw [← abs_of_nonneg h₀, ← abs_mul]
    have eq : b*(d-d') = 2*((b*d+a*e)/2-(b*d'+a*e)/2) := by ring
    rw [eq, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have ht := abs_sub_le ((b*d+a*e)/2) 0 ((b*d'+a*e)/2)
    simp only [sub_zero, zero_sub, abs_neg] at ht
    linarith
  have hp := mul_le_mul_of_nonneg_right hb (abs_nonneg (d-d'))
  linarith

theorem cube_gap_gt_height_sq {b c Z : ℤ} (bp : 0 < b) (cp : 0 < c)
    (ne : b ≠ c) (h : Z^2 < b*c) : Z^2 < |b^3-c^3| := by
  rcases lt_or_gt_of_ne ne with lt | lt
  · have hb := AxialSearch.square_lt_cube_gap bp lt
    have hc := mul_le_mul_of_nonneg_right lt.le cp.le
    exact (h.trans_le (show b*c ≤ c^2 by simpa [pow_two] using hc)).trans
      (by rw [abs_sub_comm, abs_of_pos (by linarith only [hb, sq_nonneg c] : 0 < c^3-b^3)]; exact hb)
  · have hb := AxialSearch.square_lt_cube_gap cp lt
    have hc := mul_le_mul_of_nonneg_right lt.le bp.le
    exact (h.trans_le (show b*c ≤ b^2 by simpa [pow_two, mul_comm] using hc)).trans
      (by rw [abs_of_pos (by linarith only [hb, sq_nonneg b] : 0 < b^3-c^3)]; exact hb)

theorem physical_gap_gt_height_sq {g : I → I → ℤ} {S : ℤ} (h : Physical g S)
    (i j r c : I)
    (ne : g (first r) (first c)*g (second r) (first c) ≠
      g (first r) (second c)*g (second r) (second c)) :
    (g i j)^2 < |(g (first r) (first c)*g (second r) (first c))^3 -
      (g (first r) (second c)*g (second r) (second c))^3| := by
  refine cube_gap_gt_height_sq (mul_pos (h.pos _ _) (h.pos _ _))
    (mul_pos (h.pos _ _) (h.pos _ _)) ne ?_
  simpa only [WholeSquareRarityCornerProduct.product, mul_assoc, mul_comm, mul_left_comm]
    using root_square_lt_product h i j r c

#print axioms crossed_factors
#print axioms both_small_iff
#print axioms integer_pair_gate
#print axioms additive_rectangle_gate
#print axioms zero_gap_cross_class
#print axioms opposite_alignment
#print axioms fixed_slice_width
#print axioms physical_gap_gt_height_sq

end OMA.SemiMagicCubes.WholeSquareRarityPacketGaps
