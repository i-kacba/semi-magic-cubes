import Mathlib

/-! Arithmetic, group and intersection calculations for the one-rectangle
surface. The comparison of fundamental groups, cyclic resolution and
algebraic geometry enter as the written inputs in the companion note. -/
namespace OMA.SemiMagicCubes.WholeSquareFixedRectangleAlbanese

/-- The slanted line meets the four product lines away from every double
point. The four evaluated constants are exactly the corner cubes. -/
theorem five_line_positions {a b c d : ℚ}
    (ha : 0 < a) (hab : a < b) (hac : a < c)
    (box : d^3 + a^3 = b^3 + c^3) :
    let A := a^3; let B := b^3-a^3; let C := c^3-a^3
    0 < A ∧ 0 < B ∧ 0 < C ∧
    A+B = b^3 ∧ A+C = c^3 ∧ A+B+C = d^3 ∧
    ∀ t u : ℚ, (t = 0 ∨ t = -B) → (u = 0 ∨ u = -C) → t+u ≠ A := by
  dsimp
  have hB : 0 < b^3-a^3 := sub_pos.mpr (by gcongr)
  have hC : 0 < c^3-a^3 := sub_pos.mpr (by gcongr)
  refine ⟨pow_pos ha 3, hB, hC, by ring, by ring, by linarith, ?_⟩
  intro t u ht hu
  have ht0 : t ≤ 0 := ht.elim (fun h => h.le) (fun h => h ▸ neg_nonpos.mpr hB.le)
  have hu0 : u ≤ 0 := hu.elim (fun h => h.le) (fun h => h ▸ neg_nonpos.mpr hC.le)
  linarith [pow_pos ha 3]

/-- At a double pole the degree-three leading form has no repeated
projective direction. This is the simple-root check after blowing up. -/
theorem triple_directions {K : Type*} [Field K] [CharZero K]
    {a b x y : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hxy : x ≠ 0 ∨ y ≠ 0) (h : a*x^3+b*y^3 = 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ 3*a*x^2 ≠ 0 ∧ 3*b*y^2 ≠ 0 := by
  have hx : x ≠ 0 := by
    intro hx
    have hy : y ≠ 0 := hxy.resolve_left (fun hn => hn hx)
    have hzero : b*y^3 = 0 := by simpa [hx] using h
    exact mul_ne_zero hb (pow_ne_zero _ hy) hzero
  have hy : y ≠ 0 := by
    intro hy
    have hzero : a*x^3 = 0 := by simpa [hy] using h
    exact mul_ne_zero ha (pow_ne_zero _ hx) hzero
  exact ⟨hx, hy, mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero _ hx),
    mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero _ hy)⟩

/-- Kernel calculation after the meridian cubes have been killed. The
diagonal cyclic group maps to its own deck coordinate by the identity. -/
def deck {G C A : Type*} [Group G] [Group C] [Group A]
    (f : G →* A) : G × C →* A × C where
  toFun g := (f g.1, g.2)
  map_one' := by simp
  map_mul' a b := by simp

def split_deck_kernel {G C A : Type*} [Group G] [Group C] [Group A]
    (f : G →* A) : (deck (C := C) f).ker ≃* f.ker where
  toFun g := ⟨g.1.1, congrArg Prod.fst (show deck f g.1 = 1 from g.2)⟩
  invFun g := ⟨(g.1, 1), Prod.ext g.2 rfl⟩
  left_inv g := by
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Prod.snd (show deck f g.1 = 1 from g.2)).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Smooth intersections charge at least two tangency units for each
three units of intersection multiplicity. At an ordinary triple point
the three branches also contribute one unit each before tangency. -/
theorem contact_degree_cap {ι κ : Type*} (smooth : Finset ι) (nodes : Finset κ)
    (m : ι → ℕ) (k : κ → ℕ) (d₁ d₂ : ℕ)
    (hm : ∀ i ∈ smooth, 3 ≤ m i) (hn : nodes.card ≤ 9)
    (contact : 9*(d₁+d₂) = smooth.sum m + nodes.sum (fun i => 3+k i))
    (zeros : smooth.sum (fun i => m i-1) + nodes.sum k ≤ 108) :
    d₁+d₂ ≤ 21 := by
  have hterm : ∀ i ∈ smooth, 2*m i ≤ 3*(m i-1) := by
    intro i hi
    have := hm i hi
    omega
  have hsum := Finset.sum_le_sum hterm
  simp only [← Finset.mul_sum] at hsum
  have hconst : nodes.sum (fun _ => (3:ℕ)) = 3*nodes.card := by simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib, hconst] at contact
  have budget (size tang node count degree : ℕ)
      (h₁ : 9*degree = size+(3*count+node)) (h₂ : tang+node ≤ 108)
      (h₃ : 2*size ≤ 3*tang) (h₄ : count ≤ 9) : degree ≤ 21 := by omega
  exact budget (smooth.sum m) (smooth.sum fun i => m i-1) (nodes.sum k)
    nodes.card (d₁+d₂) contact zeros hsum hn

/-- The Gauss ratio on the branch curve is raised to a square after
cubing the tangent slope. The derivative numerator is quadratic. -/
theorem gauss_derivative (A B C t : ℚ) :
    (2*t+B)*((A-t)*(A+C-t)) - t*(t+B)*(2*t-(2*A+C)) =
      -(2*A+B+C)*t^2+2*A*(A+C)*t+B*A*(A+C) := by ring

/-- Discriminant of the equation that fixes the Gauss ratio. A second
discriminant then sees the product of the four corner cubes. -/
theorem gauss_ratio_discriminant (A B C R : ℚ) :
    (R*(2*A+C)+B)^2-4*(R-1)*R*A*(A+C) =
      C^2*R^2+2*(A*(A+B+C)+(A+B)*(A+C))*R+B^2 := by ring

theorem gauss_critical_discriminant {A B C a b c d : ℚ}
    (ha : A = a^3) (hb : A+B = b^3) (hc : A+C = c^3)
    (hd : A+B+C = d^3) :
    (2*(A*(A+B+C)+(A+B)*(A+C)))^2-4*C^2*B^2 =
      16*(a*b*c*d)^3 := by
  calc
    _ = 16*(A*(A+B)*(A+C)*(A+B+C)) := by ring
    _ = _ := by rw [hd, hb, hc, ha]; ring

/-- The nonzero coefficient at infinity giving cubic variation of the
Gauss slope in a uniformizer above the pole of `t`. -/
theorem gauss_difference_at_infinity (A B C t : ℚ) :
    t*(t+B) - (A-t)*(A+C-t) = (2*A+B+C)*t-A*(A+C) := by ring

/-- An upper bound for the product of the two projective coordinate
heights gives a box for the physical roots, with unbounded ninth section. -/
theorem physical_product_cap {s d H J W₁ W₂ a x y u v e : ℕ}
    (hd : 2 ≤ d) (hH : H ≤ W₁) (hJ : J ≤ W₂) (hs : s ≤ H*J)
    (hx : x ≤ J*W₁) (hy : y ≤ J*W₁) (hu : u ≤ H*W₂) (hv : v ≤ H*W₂)
    (he : e^3+(s*a)^3 = x^3+u^3) :
    max (s*d) (max (max x y) (max (max u v) e)) ≤ d*(W₁*W₂) := by
  let W := W₁*W₂
  have hsW : s ≤ W := hs.trans (Nat.mul_le_mul hH hJ)
  have hleft : J*W₁ ≤ W := by
    simpa [W, mul_comm] using (Nat.mul_le_mul_right W₁ hJ)
  have hright : H*W₂ ≤ W := Nat.mul_le_mul_right W₂ hH
  have hWd : W ≤ d*W := by
    simpa using (Nat.mul_le_mul_right W (show 1 ≤ d by omega))
  have hsum : e^3 ≤ 2*W^3 := by
    have hx3 := Nat.pow_le_pow_left (hx.trans hleft) 3
    have hu3 := Nat.pow_le_pow_left (hu.trans hright) 3
    omega
  have hd3 : 2*W^3 ≤ (d*W)^3 := by
    calc
      2*W^3 ≤ d^3*W^3 := Nat.mul_le_mul_right _
        ((show 2 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hd 3))
      _ = (d*W)^3 := (mul_pow _ _ _).symm
  have heW : e ≤ d*W := by
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge (hsum.trans hd3)) (Nat.pow_lt_pow_left h (by decide))
  refine max_le (by simpa only [mul_comm] using Nat.mul_le_mul_right d hsW) ?_
  exact max_le (max_le (hx.trans (hleft.trans hWd)) (hy.trans (hleft.trans hWd)))
    (max_le (max_le (hu.trans (hright.trans hWd)) (hv.trans (hright.trans hWd))) heW)

/-- A primitive mixed elliptic direction with squared degrees bounded by
eleven has a degree-one projection. -/
theorem mixed_direction_degree_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cop : Nat.Coprime m n) (h : m^2+n^2 ≤ 11) : m = 1 ∨ n = 1 := by
  by_contra! hne
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  have hm3 : ¬3 ≤ m := by
    intro hlarge
    have a := Nat.pow_le_pow_left hlarge 2
    have b := Nat.pow_le_pow_left hn2 2
    norm_num at a b
    omega
  have hn3 : ¬3 ≤ n := by
    intro hlarge
    have a := Nat.pow_le_pow_left hm2 2
    have b := Nat.pow_le_pow_left hlarge 2
    norm_num at a b
    omega
  have he : m = 2 := by omega
  have hf : n = 2 := by omega
  rw [he, hf] at cop
  exact (by decide : ¬Nat.Coprime 2 2) cop

theorem mixed_direction_last_cases {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : m^2+n^2 ≤ 5) :
    (m = 1 ∧ n = 1) ∨ (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1) := by
  have hb : m ≤ 2 := by
    by_contra! hn
    have a := Nat.pow_le_pow_left hn 2
    norm_num at a
    omega
  have hc : n ≤ 2 := by
    by_contra! hn
    have a := Nat.pow_le_pow_left hn 2
    norm_num at a
    omega
  interval_cases m <;> interval_cases n <;> norm_num at *

/-- A finite critical Gauss ratio of minus one at relative gap eight
would force the square root of 130 in the point field. -/
theorem degree_four_critical_square {A B C : ℚ}
    (rel : C = 8*B)
    (h : C^2-2*(A*(A+B+C)+(A+B)*(A+C))+B^2 = 0) :
    (2*A+9*B)^2 = 130*B^2 := by
  subst C
  linear_combination -h

/-- Neither of the aligned-pole branch values can be a zero of a
mixed degree-one graph. -/
theorem aligned_poles_regular_zero {A B C t : ℚ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : (1+C/B)*t-A = 0 ∨ (1-C/B)*t-(A+C) = 0) :
    t ≠ 0 ∧ t ≠ -B := by
  have hc : C/B*B = C := div_mul_cancel₀ _ hB.ne'
  constructor
  · rintro rfl
    rcases h with h | h <;> simp at h <;> linarith
  · rintro rfl
    rcases h with h | h <;> nlinarith only [h, hc, hA, hB, hC]

/-- Two tangent evaluations with nonzero summands must have the same
complex multiplication phase. -/
theorem matching_tangent_phases {K : Type*} [Field K] {a b r s : K}
    (ha : a ≠ 0) (h : a+b = 0) (h' : r*a+s*b = 0) : r = s := by
  have hb : b = -a := by linear_combination h
  subst b
  apply mul_right_cancel₀ ha
  linear_combination h'

/-- Nine exceptional lines, six split pole fibres and four split finite
levels account for the geometric elliptic components. -/
theorem elliptic_component_count : (9+6*3+4*9*3 : ℕ) = 135 := by decide

/-- A noncommuting pair in one factor forces the other factor to
vanish when simultaneous centralizers of noncommuting pairs are trivial. -/
theorem commuting_image_kills_other {G H K : Type*} [Group G] [Group H] [Group K]
    (f : G × H →* K)
    (centralizer : ∀ a b c : K, a*b ≠ b*a → a*c = c*a → b*c = c*b → c = 1)
    {x y : G} (h : f (x, 1)*f (y, 1) ≠ f (y, 1)*f (x, 1)) (z : H) :
    f (1, z) = 1 := by
  apply centralizer (f (x, 1)) (f (y, 1)) _ h
  · rw [← map_mul, ← map_mul]
    simp
  · rw [← map_mul, ← map_mul]
    simp

/-- The two canonical height comparisons give an explicit logarithmic
cutoff once the effective Vojta constants are supplied. -/
theorem effective_height_input {h k z d c₀ c₁ ε : ℝ}
    (hε : ε < 1) (lower : h-c₀ ≤ k) (upper : k ≤ ε*h+c₁)
    (physical : z ≤ d+h) : z ≤ d+(c₀+c₁)/(1-ε) := by
  have hh : h*(1-ε) ≤ c₀+c₁ := by nlinarith only [lower, upper]
  exact physical.trans (add_le_add (le_refl d) ((le_div_iff₀ (sub_pos.mpr hε)).mpr hh))

#print axioms five_line_positions
#print axioms triple_directions
#print axioms split_deck_kernel
#print axioms contact_degree_cap
#print axioms gauss_derivative
#print axioms gauss_ratio_discriminant
#print axioms gauss_critical_discriminant
#print axioms gauss_difference_at_infinity
#print axioms physical_product_cap
#print axioms mixed_direction_degree_one
#print axioms mixed_direction_last_cases
#print axioms degree_four_critical_square
#print axioms aligned_poles_regular_zero
#print axioms matching_tangent_phases
#print axioms elliptic_component_count
#print axioms commuting_image_kills_other
#print axioms effective_height_input

end OMA.SemiMagicCubes.WholeSquareFixedRectangleAlbanese
