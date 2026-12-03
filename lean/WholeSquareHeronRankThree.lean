import WholeSquareHeronDirectionMatroid

/-! Local order, contact, and finite-direction arithmetic for rank-three matching. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRankThree

open scoped BigOperators

/-- Squared Hadamard and the rank-three lattice covolume lower bound. -/
theorem rank_three_coefficient {B μ v a : ℚ} (cov : μ^3 ≤ 4*v^2)
    (had : a^2*v^2 ≤ B^3) : a^2*μ^3 ≤ 4*B^3 := by
  calc
    a^2*μ^3 ≤ a^2*(4*v^2) := mul_le_mul_of_nonneg_left cov (sq_nonneg _)
    _ = 4*(a^2*v^2) := by ring
    _ ≤ 4*B^3 := mul_le_mul_of_nonneg_left had (by norm_num)

/-- A pole-free flex packet cannot occur at order-three inertia. -/
theorem flex_inertia_no_empty_line {a b c r : ℕ} (hr : 0 < r) (hr' : r < 3)
    (ha : a%3=r) (hb : b%3=r) (hc : c%3=r) (h : a+b=c) : False := by omega

/-- The order forced on the phase-adjusted sum in a three-pole line
with one higher order is itself higher than that slot. -/
theorem higher_cayley_order {a b c : ℕ} (hb : a < b)
    (eq : c+2*a=3*b) : b < c := by omega

/-- Once a mixed all-origin line produces all three levels, a line
with two middle readings and one highest reading is impossible. -/
theorem highest_slot_impossible {a b c u : ℕ} (hab : a < b) (hbc : b < c)
    (allowed : u=a ∨ u=b ∨ u=c) (eq : u+2*b=3*c) : False := by omega

/-- The odd Cayley difference at a shared shift has this first term. -/
theorem cubic_shift_difference {F : Type*} [CommRing F] (u v s : F) :
    u^3-(u-s)^3-v^3+(v-s)^3=3*s*(u-v)*(u+v-s) := by ring

/-- The union of the finite logs and their pairwise differences cannot
have an extra lower-order direction when the difference space has two
distinct orders above their common finite order. -/
theorem no_fourth_order {m b c d : ℕ} (mb : m ≤ b) (bc : b < c) (cd : c < d)
    (allowed : ∀ t ∈ ({m,b,c,d} : Finset ℕ), t=m ∨ t=c ∨ t=d) : m=b := by
  have hb := allowed b (by simp)
  omega

/-- Once common-order transverse directions span the annihilator,
a pole cannot have higher than the immersion order. -/
theorem matched_minimal_order {m p j shift : ℕ} (hm : 0 < m) (mp : m ≤ p)
    (transverse : j=shift+3*p) (weak : m < p → j ≤ p) : p=m := by omega

/-- In a mixed cross the largest weak order is smaller than the
order that a one-pole line would force for a weak arm. -/
theorem mixed_cross_arm_impossible {m b c p r : ℕ} (hm : 0 < m)
    (three_pole : c+2*m=3*b) (weakly : b≤p) (edge : 3*p≤r) (maximal : r≤c) : False := by
  omega

abbrev I := Fin 3

private def rectangle (a : I → I → ℚ) (i j : I) :=
  ∑ r : I, ∑ c : I, if r≠i ∧ c≠j then a r c else 0

/-- In a diagonal pole footprint, these are the inverse root orders
before shifting the diagonal to zero. -/
theorem permutation_contact_orders (q : ℚ) (s : I → ℚ) (i j : I) :
    rectangle (fun r c => (q-(∑ k,s k))/4 + (if r=c then 0 else (s r+s c)/2)) i j =
      q - (if i=j then s i else 0) := by
  fin_cases i <;> fin_cases j <;> simp [rectangle,Fin.sum_univ_three] <;> ring

/-- The inverse root orders for any cross with common arm deficit. -/
theorem cross_contact_orders (a b c : ℚ) (i j : I) :
    rectangle (fun r s => (a-c)/4 +
      (if r=0 ∧ s=0 then b else if r=0 ∨ s=0 then (c-b)/2 else 0)) i j =
      a-(if i=0 ∧ j=0 then c else if i=0 ∨ j=0 then b else 0) := by
  fin_cases i <;> fin_cases j <;> simp [rectangle,Fin.sum_univ_three] <;> ring

/-- The order flag on a rank-one transverse inversion cross with a
weak centre gives the smooth and the higher-order alternatives. -/
theorem inversion_cross_levels {p c d s : ℕ} (fp : d+2*p=3*c)
    (edge : s=3*p) (level : s=c ∨ s=d) :
    (s=c ∧ c=3*p) ∨ ∃ r, s=d ∧ p=3*r ∧ c=5*r ∧ d=9*r := by
  rcases level with h | h
  · exact Or.inl ⟨h,by omega⟩
  · exact Or.inr ⟨p/3,h,by omega,by omega,by omega⟩

/-- The equal nonzero residues of the pole and centre eliminate the
extra numerical alternative in the order-three cross. -/
theorem flex_cross_levels {p b c d s : ℕ} (pd : p<c)
    (fp : d+2*p=3*c) (edge : s=b+3*p) (hbp : b=p ∨ b=c ∨ b=d)
    (level : s=c ∨ s=d) (inertia : p%3=c%3) (unram : p%3≠0) :
    (s=c ∧ b=p ∧ c=4*p) ∨ ∃ r, s=d ∧ p=2*r ∧ b=c ∧ c=5*r ∧ d=11*r := by
  rcases hbp with h | h | h <;> rcases level with hs | hs
  · exact Or.inl ⟨hs,h,by omega⟩
  · omega
  · omega
  · exact Or.inr ⟨p/2,hs,by omega,h,by omega,by omega⟩
  · omega
  · omega

/-- The exact mixed Heron orders after the branch has been made
primitive on its normalization. -/
theorem mixed_contact_digits {k₂ c₂ k₃ c₃ : ℕ}
    (two : c₂=1 ∨ c₂=3 ∨ c₂=5) (three : c₃=1 ∨ c₃=4 ∨ c₃=5)
    (order₂ : k₂=3*c₂) (order₃ : k₃=2*c₃) :
    (k₂=3 ∨ k₂=9 ∨ k₂=15) ∧ (k₃=2 ∨ k₃=8 ∨ k₃=10) := by omega

/-- Each mixed inversion point contributes at most three branches,
and the origin contributes at most nine. -/
theorem inversion_branch_cap {ambient hasOrigin mixed origin : ℕ}
    (atMost : ambient≤64) (present : hasOrigin≤1)
    (mixedBound : mixed≤3*(ambient-hasOrigin)) (originBound : origin≤9*hasOrigin) :
    mixed+origin≤198 := by omega

/-- At the higher order flex contact the weighted leading system is
étale in its two rescaled weak coordinates. -/
theorem weighted_flex_jacobian {F : Type*} [Field F] [CharZero F] {a b c y z : F}
    (ha : a≠0) (hc : c≠0) (hy : y≠0)
    (first : y^3+a*z=0) (second : b*z+c*y=0) :
    3*b*y^4-a*c*y^2≠0 := by
  have h : y*(b*y^2-a*c)=0 := by linear_combination b*first-a*second
  have prod := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy)
  have det : 3*b*y^4-a*c*y^2=2*a*c*y^2 := by
    linear_combination (3*y^2)*(prod)
  rw [det]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hc) (pow_ne_zero _ hy)

/-- For an all-origin branch the nine log orders give the same four-root
product orders. Primitivity sets that common order to zero. -/
theorem all_origin_local_order {e m k p : ℕ}
    (order : 6*m+3*e*p=e*k) (primitive : p=0) : 6*m=e*k := by
  simpa [primitive] using order

/-- The total all-origin contact on the quotient has the same weighted
budget obtained upstairs after summing each full inertia orbit. -/
theorem all_origin_contact_budget {h k m : ℕ} (bound : m≤9) (order : h*k=6*m) :
    h*k≤54 := by omega

/-- If only all-origin points ramify on a sextic quotient, the weighted
bound and Heron degree congruence leave only weight zero or six. -/
theorem origin_only_total {k n d : ℕ} (bound : k≤9) (degree : k+6*n=12*d) :
    k=0 ∨ k=6 := by omega

/-- A nontrivial inertia divisor has to survive if a quotient of a
genus-at-least-two curve has genus at most one. -/
theorem low_genus_needs_ramification {g b h R : ℤ} (hg : 2≤g) (hb : b≤1)
    (hh : 0<h) (rh : 2*g-2=h*(2*b-2)+R) : 0<R := by
  have hnon := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh) (show 2*b-2≤0 by omega)
  omega

/-- Riemann–Hurwitz genus bounds when the fixed-branch counts are
198, 243 and 9 for orders two, three and six respectively. -/
theorem low_genus_fixed_caps {g b f₂ f₃ f₆ : ℤ} (hb : b≤1)
    (two : f₂≤198) (three : f₃≤243) (six : f₆≤9) :
    (2*g-2=2*(2*b-2)+f₂ → g≤100) ∧
    (2*g-2=3*(2*b-2)+2*f₃ → g≤244) ∧
    (2*g-2=6*(2*b-2)+f₂+2*f₃+2*f₆ → g≤352) := by omega

#print axioms rank_three_coefficient
#print axioms flex_inertia_no_empty_line
#print axioms higher_cayley_order
#print axioms highest_slot_impossible
#print axioms cubic_shift_difference
#print axioms no_fourth_order
#print axioms matched_minimal_order
#print axioms mixed_cross_arm_impossible
#print axioms permutation_contact_orders
#print axioms cross_contact_orders
#print axioms inversion_cross_levels
#print axioms flex_cross_levels
#print axioms mixed_contact_digits
#print axioms inversion_branch_cap
#print axioms weighted_flex_jacobian
#print axioms all_origin_local_order
#print axioms all_origin_contact_budget
#print axioms origin_only_total
#print axioms low_genus_needs_ramification
#print axioms low_genus_fixed_caps
end OMA.SemiMagicCubes.WholeSquareHeronRankThree
