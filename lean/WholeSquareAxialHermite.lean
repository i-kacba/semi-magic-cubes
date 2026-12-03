import Mathlib

/-! The rank-three Hermite inequality from elementary replacement
inequalities. All lengths here are squared lengths. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialHermite

def determinant (A B C u v w : ℝ) : ℝ :=
  A*B*C - A*w^2 - B*v^2 - C*u^2 + 2*u*v*w

private theorem positive_loss {r s x y z : ℝ}
    (hr : 0 ≤ r ∧ r ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    r*x^2+s*(r*y^2+z^2-r*x*y*z) ≤ 2 := by
  have xz : x*z ≤ 1 := (mul_le_mul_of_nonneg_right hx.2 hz.1).trans (by simpa using hz.2)
  have ys : y^2 - x*y*z ≤ 1-x*z := by
    have H := mul_le_mul_of_nonneg_right hy.2 (sub_nonneg.mpr xz)
    nlinarith only [H,mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  have g : r*(y^2-x*y*z) ≤ 1-x*z :=
    (mul_le_mul_of_nonneg_left ys hr.1).trans (by
      simpa using mul_le_mul_of_nonneg_right hr.2 (sub_nonneg.mpr xz))
  have xx : r*x^2 ≤ x := by
    have H := mul_le_mul_of_nonneg_right hr.2 (sq_nonneg x)
    nlinarith only [H,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have zz : z^2 ≤ z := by nlinarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  have Q : r*y^2+z^2-r*x*y*z ≤ z+(1-x*z) := by linarith only [g,zz]
  have Q0 : 0 ≤ z+(1-x*z) := add_nonneg hz.1 (sub_nonneg.mpr xz)
  have H := (mul_le_mul_of_nonneg_left Q hs.1).trans
    (by simpa using mul_le_mul_of_nonneg_right hs.2 Q0)
  nlinarith only [H,xx,mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hz.2)]

private theorem negative_loss {r s x y z : ℝ}
    (hr : 0 ≤ r ∧ r ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (cut : r*(x+y)+z ≤ r+1) :
    r*x^2+s*(r*y^2+z^2+r*x*y*z) ≤ 2 := by
  have Hs := mul_le_mul_of_nonneg_right hs.2
    (show 0 ≤ r*y^2+z^2+r*x*y*z by
      exact add_nonneg (add_nonneg (mul_nonneg hr.1 (sq_nonneg y)) (sq_nonneg z))
        (mul_nonneg (mul_nonneg (mul_nonneg hr.1 hx.1) hy.1) hz.1))
  suffices B : r*(x^2+y^2+x*y*z)+z^2 ≤ 2 by nlinarith only [Hs,B]
  by_cases h : x+y ≤ 1
  · have H : x^2+y^2+x*y*z ≤ 1 := by
      have E := pow_le_pow_left₀ (add_nonneg hx.1 hy.1) h 2
      nlinarith only [E,mul_nonneg (mul_nonneg hx.1 hy.1) (show 0≤2-z by linarith only [hz.2])]
    have R := mul_le_mul_of_nonneg_left H hr.1
    have Z := pow_le_pow_left₀ hz.1 hz.2 2
    linarith only [R,Z,hr.2]
  · let t := x+y-1
    have ht : 0 ≤ t ∧ t ≤ 1 := ⟨by linarith, by linarith only [hx.2,hy.2]⟩
    have p : t ≤ x*y := by
      dsimp [t]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]
    have lz : z ≤ 1-r*t := by dsimp [t]; nlinarith only [cut]
    have Q : x^2+y^2+x*y*z ≤ 1+t^2+t*z := by
      have E := mul_le_mul_of_nonneg_right p (show 0≤2-z by linarith only [hz.2])
      dsimp [t] at E ⊢
      nlinarith only [E]
    have R := mul_le_mul_of_nonneg_left Q hr.1
    have U := mul_le_mul_of_nonneg_left lz (mul_nonneg hr.1 ht.1)
    have V := pow_le_pow_left₀ hz.1 lz 2
    nlinarith only [R,U,V,hr.2,mul_nonneg hr.1
      (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]

/-- Sharp rank-three lower bound. The last condition is needed only for a
negative product of the three off-diagonal entries. -/
theorem reduced_three {A B C u v w : ℝ} (A0 : 0 < A) (ab : A ≤ B) (bc : B ≤ C)
    (hu : 2*|u| ≤ A) (hv : 2*|v| ≤ A) (hw : 2*|w| ≤ B)
    (cut : u*v*w < 0 → 2*(|u|+|v|+|w|) ≤ A+B) :
    A*B*C ≤ 2*determinant A B C u v w := by
  have B0 := A0.trans_le ab
  have C0 := B0.trans_le bc
  let r := A/B
  let s := B/C
  let x := 2*|u|/A
  let y := 2*|v|/A
  let z := 2*|w|/B
  have hr : 0 ≤ r ∧ r ≤ 1 := ⟨div_nonneg A0.le B0.le, (div_le_one B0).mpr ab⟩
  have hs : 0 ≤ s ∧ s ≤ 1 := ⟨div_nonneg B0.le C0.le, (div_le_one C0).mpr bc⟩
  have hx : 0 ≤ x ∧ x ≤ 1 := ⟨div_nonneg (by positivity) A0.le, (div_le_one A0).mpr hu⟩
  have hy : 0 ≤ y ∧ y ≤ 1 := ⟨div_nonneg (by positivity) A0.le, (div_le_one A0).mpr hv⟩
  have hz : 0 ≤ z ∧ z ≤ 1 := ⟨div_nonneg (by positivity) B0.le, (div_le_one B0).mpr hw⟩
  have hf : 0 ≤ A*B*C := by positivity
  rcases lt_or_ge (u*v*w) 0 with neg|pos
  · have cut' : r*(x+y)+z ≤ r+1 := by
      have H := cut neg
      dsimp [r,x,y,z]
      apply (mul_le_mul_iff_right₀ B0).mp
      field_simp [A0.ne',B0.ne']
      linarith only [H]
    have H := mul_le_mul_of_nonneg_right (negative_loss hr hs hx hy hz cut') hf
    have E : (r*x^2+s*(r*y^2+z^2+r*x*y*z))*(A*B*C) =
        4*(A*w^2+B*v^2+C*u^2-2*u*v*w) := by
      have hp : |u| * |v| * |w| = -(u*v*w) := by
        rw [← abs_mul,← abs_mul,abs_of_neg neg]
      dsimp [r,s,x,y,z]
      field_simp [A0.ne',B0.ne',C0.ne']
      simp only [sq_abs]
      linear_combination 8*hp
    rw [E] at H
    unfold determinant
    linarith only [H]
  · have H := mul_le_mul_of_nonneg_right (positive_loss hr hs hx hy hz) hf
    have E : (r*x^2+s*(r*y^2+z^2-r*x*y*z))*(A*B*C) =
        4*(A*w^2+B*v^2+C*u^2-2*u*v*w) := by
      have hp : |u| * |v| * |w| = u*v*w := by
        rw [← abs_mul,← abs_mul,abs_of_nonneg pos]
      dsimp [r,s,x,y,z]
      field_simp [A0.ne',B0.ne',C0.ne']
      simp only [sq_abs]
      linear_combination -8*hp
    rw [E] at H
    unfold determinant
    linarith only [H]

/-- Hadamard in rank three, with the equality criterion when the first two
vectors are independent. -/
theorem hadamard_three {A B C u v w : ℝ} (A0 : 0 < A) (C0 : 0 < C)
    (minor : 0 < A*B-u^2) :
    determinant A B C u v w ≤ A*B*C ∧
      (determinant A B C u v w = A*B*C ↔ u=0 ∧ v=0 ∧ w=0) := by
  have e : A*(A*B*C-determinant A B C u v w) =
      A*C*u^2+(A*B-u^2)*v^2+(A*w-u*v)^2 := by unfold determinant; ring
  have p := mul_pos A0 C0
  have h₁ := mul_nonneg p.le (sq_nonneg u)
  have h₂ := mul_nonneg minor.le (sq_nonneg v)
  have h₃ := sq_nonneg (A*w-u*v)
  constructor
  · apply (mul_le_mul_iff_left₀ A0).mp
    linarith only [e,h₁,h₂,h₃]
  · constructor
    · intro h
      rw [h,sub_self,mul_zero] at e
      have zu : u=0 := by
        by_contra hu
        linarith only [e,mul_pos p (sq_pos_of_ne_zero hu),h₂,h₃]
      have zv : v=0 := by
        by_contra hv
        linarith only [e,h₁,mul_pos minor (sq_pos_of_ne_zero hv),h₃]
      have zw : w=0 := by
        by_contra hw
        have h := sq_pos_of_ne_zero (mul_ne_zero A0.ne' hw)
        simp only [zu,zv,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,sub_zero,zero_add] at e
        linarith only [e,h,h₁,h₂]
      exact ⟨zu,zv,zw⟩
    · rintro ⟨rfl,rfl,rfl⟩
      simp [determinant]

#print axioms reduced_three
#print axioms hadamard_three

end OMA.SemiMagicCubes.WholeSquareAxialHermite

