import WholeSquareRarityPrincipalClass

/-! Arithmetic separation for the signed eight-root minor-arc statistic. -/
namespace OMA.SemiMagicCubes.WholeSquareRaritySignedMinor

theorem cube_gap_gt_square {x y : ℤ} (pos : 0 < x) (xy : x < y) :
    y ^ 2 < y ^ 3 - x ^ 3 := by
  have step : 1 ≤ y - x := by omega
  have yp : 0 < y := pos.trans xy
  have greater : y ^ 2 < y ^ 2 + y*x + x^2 := by
    nlinarith only [mul_pos yp pos, sq_nonneg x]
  have prod := mul_le_mul_of_nonneg_right step
    (show 0 ≤ y ^ 2 + y*x + x^2 from (sq_nonneg y).trans greater.le)
  nlinarith only [greater, prod]

/-- In a short window the probe cannot coincide with, or lie below, a visible
far corner whose positive gap already exceeds the window radius. -/
theorem beyond_visible {F j v G H : ℤ} (value : F = v ^ 3 + G)
    (wide : H < G) (near : |F - j ^ 3| ≤ H) : v < j := by
  by_contra order
  have cp := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have ih : j ^ 3 ≤ v ^ 3 := cp.monotone (by omega : j ≤ v)
  have up := (abs_le.mp near).2
  omega

/-- A known positive gap modulus exceeding the window removes every
nonzero discrepancy while preserving every exact completion. -/
theorem visible_gap_sieve {F j v G H : ℤ} (value : F = v ^ 3 + G)
    (wide : H < G) (near : |F - j ^ 3| ≤ H) :
    G ∣ j ^ 3 - v ^ 3 ↔ F = j ^ 3 := by
  constructor
  · intro dv
    have d : G ∣ F - j ^ 3 := by
      obtain ⟨k, hk⟩ := dv
      exact ⟨1-k, by nlinarith only [value, hk]⟩
    by_contra hn
    have nne : 0 < |F - j ^ 3| := abs_pos.mpr (sub_ne_zero.mpr hn)
    have dt : G ∣ |F - j ^ 3| := by
      obtain ⟨k, hk⟩ := d
      rcases le_total 0 (F - j ^ 3) with hp | hm
      · exact ⟨k, by rw [abs_of_nonneg hp, hk]⟩
      · exact ⟨-k, by rw [abs_of_nonpos hm, hk, mul_neg]⟩
    exact (not_le_of_gt (near.trans_lt wide)) (Int.le_of_dvd nne dt)
  · intro e
    rw [← e, value, add_sub_cancel_left]

theorem opposite_step_gcd_dvd {u v w j : ℤ} (d : ℤ)
    (left : d ∣ w - u) (right : d ∣ j - v) :
    d ∣ v ^ 3 + w ^ 3 - u ^ 3 - j ^ 3 := by
  obtain ⟨l, hl⟩ := left
  obtain ⟨r, hr⟩ := right
  refine ⟨l*(w^2+w*u+u^2) - r*(j^2+j*v+v^2), ?_⟩
  linear_combination (w^2+w*u+u^2)*hl - (j^2+j*v+v^2)*hr

theorem equal_step_defect (u v s : ℤ) :
    (v+s)^3 - v^3 - ((u+s)^3 - u^3) = 3*s*(v-u)*(v+u+s) := by
  ring

theorem opposite_product_floor {u v w j H : ℤ} (jp : 0 < j)
    (wide : H < 3*(v-u)*(w-u)*(v+w))
    (near : |v^3+w^3-u^3-j^3| ≤ H) :
    j < v+w-u ∧ j^2-H < 3*(v-u)*(w-u)*(v+w) := by
  have balance : (v+w-u)^3 - (v^3+w^3-u^3) = 3*(v-u)*(w-u)*(v+w) := by
    ring
  have jt : j < v+w-u := by
    by_contra contra
    have order : v+w-u ≤ j := le_of_not_gt contra
    have cp := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
    have cubes : (v+w-u)^3 ≤ j^3 := cp.monotone order
    linarith only [balance, wide, cubes, (abs_le.mp near).1]
  have lower := cube_gap_gt_square jp jt
  have squares := pow_le_pow_left₀ jp.le jt.le 2
  exact ⟨jt, by linarith only [balance, lower, squares, (abs_le.mp near).2]⟩

theorem unique_visible_repeat {C E h k : ℤ} (hp : 0 < h) (kp : 0 < k)
    (distinct : h ≠ k) {i j i' j' : Fin 2}
    (first : C + (i.val : ℤ)*k = E + (j.val : ℤ)*h)
    (second : C + (i'.val : ℤ)*k = E + (j'.val : ℤ)*h) :
    i = i' ∧ j = j' := by
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    norm_num at first second ⊢ <;> omega

private theorem fourth_unit : ∀ x : ZMod 5, x ≠ 0 → x ^ 4 = 1 := by
  decide +kernel

/-- These are the incompatible two directional derivatives of the Euler
sextic at (1,0) and (2,1) under a cube-plus-sixth-power decomposition. -/
theorem euler_mod_five_derivatives (a b d l m : ZMod 5)
    (root : a + d*l^2 = 0)
    (first : 3*(d*l^2)^2*(b+2*d*l*m) = 1)
    (second : 3*(d*(2*l+m)^2)^2*(4*a+b+2*d*l*(2*l+m)) = 4) :
    False := by
  have l0 : l ≠ 0 := by
    intro z
    simp [z] at first
    exact (by decide : (0 : ZMod 5) ≠ 1) first
  have l1 : 2*l+m ≠ 0 := by
    intro z
    simp [z] at second
    exact (by decide : (0 : ZMod 5) ≠ 4) second
  have n0 : (d*l^2)^2 = d^2 := by
    calc
      _ = d^2*l^4 := by ring
      _ = _ := by rw [fourth_unit l l0, mul_one]
  have n1 : (d*(2*l+m)^2)^2 = d^2 := by
    calc
      _ = d^2*(2*l+m)^4 := by ring
      _ = _ := by rw [fourth_unit _ l1, mul_one]
  have step : 4*a+b+2*d*l*(2*l+m) = b+2*d*l*m := by
    linear_combination 4*root
  rw [n0] at first
  rw [n1, step, first] at second
  exact (by decide : (1 : ZMod 5) ≠ 4) second

theorem euler_natural_fixed {m z : ℚ} (hm : m ≠ 0)
    (h : 3*m^3*z^2+m^3-1 = 0) : m = 1 ∧ z = 0 := by
  have reciprocal : (1/m)^3 = 1+3*z^2 := by
    rw [div_pow, one_pow, div_eq_iff (pow_ne_zero 3 hm)]
    linear_combination -h
  have hz := CubeProgressions.one_plus_three_square reciprocal
  have one : m^3 = 1 := by
    rw [hz] at h
    nlinarith only [h]
  exact ⟨(Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
    (by simpa using one), hz⟩

#print axioms cube_gap_gt_square
#print axioms beyond_visible
#print axioms visible_gap_sieve
#print axioms opposite_step_gcd_dvd
#print axioms equal_step_defect
#print axioms opposite_product_floor
#print axioms unique_visible_repeat
#print axioms euler_mod_five_derivatives
#print axioms euler_natural_fixed

end OMA.SemiMagicCubes.WholeSquareRaritySignedMinor
