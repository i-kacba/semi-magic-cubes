import CubeProgressions

/-! Affine group-law operations on a difference cubic with a fixed third lift. -/
namespace OMA.SemiMagicCubes.WholeSquareBandAffineLifts

section Field

variable {K : Type*} [Field K]

def rotate (h t : K) : K := -(h^2)/(t+h)
def rotateTwice (h t : K) : K := -h-h^2/t
def reflect (h t : K) : K := -t-h

/-- For the flex `(r,0)` with gap `r^3`, the negative of the proposed
translation lies on the secant through `(x,y)` and the flex. -/
theorem flex_secant (r x y : K) (xn : x ≠ 0) (on : x^3-y^3=r^3) :
    (r*y/x)^3-(-r^2/x)^3=r^3 ∧
      (-r*y/x)*(x-r)=y*(r^2/x-r) ∧
      (-r^2/x)^3=rotate (r^3) (y^3) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [div_pow]
    field_simp [xn]
    linear_combination -r^3*on
  · field_simp [xn]
    ring
  · have eq : y^3+r^3=x^3 := by linear_combination -on
    rw [rotate, eq, div_pow]
    ring

theorem rotation_twice_value (r x y : K) (yn : y ≠ 0) (on : x^3-y^3=r^3) :
    (-r*x/y)^3=rotateTwice (r^3) (y^3) := by
  rw [rotateTwice, div_pow]
  field_simp [yn]
  linear_combination -r^3*on

theorem rotation_fixed (h t : K) (tn : t ≠ 0) (tp : t+h ≠ 0) :
    (rotate h t=t ↔ t^2+h*t+h^2=0) ∧
      (rotateTwice h t=t ↔ t^2+h*t+h^2=0) := by
  constructor
  · rw [rotate, div_eq_iff tp]
    constructor <;> intro e <;> linear_combination -e
  · unfold rotateTwice
    constructor
    · intro e
      field_simp [tn] at e
      linear_combination -e
    · intro e
      field_simp [tn]
      linear_combination -e

theorem reflected_values (h t : K) :
    rotate h (reflect h t)=h^2/t ∧
      rotateTwice h (reflect h t)=-h+h^2/(t+h) := by
  have eq : reflect h t+h = -t := by unfold reflect; ring
  constructor
  · rw [rotate, eq, div_neg, neg_div, neg_neg]
  · rw [rotateTwice, show reflect h t = -(t+h) by unfold reflect; ring, div_neg, sub_neg_eq_add]

theorem reflection_fixed (h t : K) (tn : t ≠ 0) (tp : t+h ≠ 0) :
    (reflect h t=t ↔ 2*t= -h) ∧
      (rotate h (reflect h t)=t ↔ t=h) ∧
      (rotateTwice h (reflect h t)=t ↔ t= -(2*h)) := by
  rw [(reflected_values h t).1, (reflected_values h t).2]
  refine ⟨?_, ?_, ?_⟩
  · unfold reflect
    constructor <;> intro e <;> linear_combination -e
  · rw [div_eq_iff tn]
    constructor
    · intro e
      have fact : (t-h)*(t+h)=0 := by linear_combination -e
      exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right tp)
    · intro e
      rw [e]
      ring
  · constructor
    · intro e
      field_simp [tp] at e
      have fact : t*(t+2*h)=0 := by linear_combination -e
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp fact).resolve_left tn)
    · intro e
      field_simp [tp]
      rw [e]
      ring

/-- At an exceptional rotation level `a`, the remaining multipliers of
the lift functions are constants divided by a coordinate cube. -/
theorem rotation_lift_factors (h t a : K) (tn : t ≠ 0) (tp : t+h ≠ 0)
    (ha : a^2+h*a+h^2=0) :
    rotate h t-a=(-a)*(t-a)/(t+h) ∧
      rotateTwice h t-a=(-(h+a))*(t-a)/t := by
  constructor
  · unfold rotate
    field_simp [tp]
    linear_combination -ha
  · unfold rotateTwice
    field_simp [tn]
    linear_combination -ha

theorem reflection_lift_factors [CharZero K] (h t : K) (tn : t ≠ 0) (tp : t+h ≠ 0) :
    reflect h t+h/2=-(t+h/2) ∧
      rotate h (reflect h t)-h=(-h)*(t-h)/t ∧
      rotateTwice h (reflect h t)+2*h=h*(t+2*h)/(t+h) := by
  rw [(reflected_values h t).1, (reflected_values h t).2]
  refine ⟨?_, ?_, ?_⟩
  · unfold reflect
    ring
  · field_simp [tn]
    ring
  · field_simp [tp]
    ring

end Field

theorem no_real_rotation_level {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {h t : F} (hn : h ≠ 0) : t^2+h*t+h^2 ≠ 0 := by
  intro e
  nlinarith only [e, sq_nonneg (2*t+h), sq_pos_of_ne_zero hn]

theorem exceptional_reflections_leave_positive {r x y z : ℝ}
    (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    -z < 0 ∧ -r*z/y < 0 ∧ -r*y/x < 0 := by
  refine ⟨neg_neg_of_pos hz, ?_, ?_⟩
  · simpa only [neg_mul, neg_div] using neg_neg_of_pos (div_pos (mul_pos hr hz) hy)
  · simpa only [neg_mul, neg_div] using neg_neg_of_pos (div_pos (mul_pos hr hy) hx)

private theorem cube_injective : Function.Injective (fun x : ℚ => x^3) :=
  (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective

theorem physical_gap_noncube {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (ne : x ≠ y) (a : ℚ) :
    x^3-y^3 ≠ a^3 := by
  intro e
  have an : a ≠ 0 := by
    rintro rfl
    apply ne
    apply cube_injective
    norm_num at e
    linarith
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    y a x hy.ne' an hx.ne' (by linarith)

theorem physical_gap_not_twice_cube {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (ne : x ≠ y) (a : ℚ) : x^3-y^3 ≠ 2*a^3 := by
  intro e
  have pr : x^3+(-y)^3=2*a^3 := by linear_combination e
  rcases CubeProgressions.rational_cube_progression.mp pr with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · linarith
  · exact ne (by simpa using hb)

theorem physical_shift_regular {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (xy : x ≠ y) (yz : y ≠ z) :
    let h := x^3-y^3
    let s := z^3-y^3
    s ≠ -h ∧ 2*s ≠ h ∧ s ≠ 2*h := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> intro e
  · have pr : x^3+z^3=2*y^3 := by linarith
    rcases CubeProgressions.rational_cube_progression.mp pr with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact xy ha
    · exact hy.ne' ha
  · have pr : x^3+y^3=2*z^3 := by linarith
    rcases CubeProgressions.rational_cube_progression.mp pr with ⟨_, hb⟩ | ⟨ha, _⟩
    · exact yz hb.symm
    · exact hz.ne' ha
  · have pr : y^3+z^3=2*x^3 := by linarith
    rcases CubeProgressions.rational_cube_progression.mp pr with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact xy ha.symm
    · exact hx.ne' ha

/-- Every nonidentity change of the branch value on the torsion list
fails at a physical band. The translations by the infinity subgroup
act trivially on the branch value. -/
theorem physical_fixed_level_excluded {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    let h := x^3-y^3
    let a := -(z^3-y^3)
    rotate h a ≠ a ∧ rotateTwice h a ≠ a ∧ reflect h a ≠ a ∧
      rotate h (reflect h a) ≠ a ∧ rotateTwice h (reflect h a) ≠ a := by
  let h := x^3-y^3
  let s := z^3-y^3
  let a := -s
  change rotate h a ≠ a ∧ rotateTwice h a ≠ a ∧ reflect h a ≠ a ∧
    rotate h (reflect h a) ≠ a ∧ rotateTwice h (reflect h a) ≠ a
  have hn : h ≠ 0 := sub_ne_zero.mpr (cube_injective.ne xy)
  have an : a ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr (cube_injective.ne yz.symm))
  have ap : a+h ≠ 0 := by
    have eq : a+h=x^3-z^3 := by dsimp [a, s, h]; ring
    rw [eq]
    exact sub_ne_zero.mpr (cube_injective.ne xz)
  obtain ⟨r₁, r₂⟩ := rotation_fixed h a an ap
  obtain ⟨i₀, i₁, i₂⟩ := reflection_fixed h a an ap
  obtain ⟨n₁, n₀, n₂⟩ := physical_shift_regular hx hy hz xy yz
  exact ⟨fun e => no_real_rotation_level hn (r₁.mp e),
    fun e => no_real_rotation_level hn (r₂.mp e),
    fun e => n₀ (by dsimp [a, s, h] at e ⊢; linarith only [i₀.mp e]),
    fun e => n₁ (by dsimp [a, s, h] at e ⊢; linarith only [i₁.mp e]),
    fun e => n₂ (by dsimp [a, s, h] at e ⊢; linarith only [i₂.mp e])⟩

/-- Every finite branch value of the generalized Fermat cover has
no rational lift if the gaps are realized by a positive triple. -/
theorem physical_finite_branch_empty {a b c x y z : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ab : a ≠ b) (bc : b ≠ c)
    (left : x^3-y^3=a^3-b^3) (right : z^3-y^3=c^3-b^3)
    (branch : y^3=0 ∨ x^3=0 ∨ z^3=0) : False := by
  rcases branch with hy | hx | hz
  · exact physical_gap_noncube ha hb ab x (by linarith only [left, hy])
  · exact physical_gap_noncube hb ha ab.symm y (by linarith only [left, hx])
  · exact physical_gap_noncube hb hc bc y (by linarith only [right, hz])

/-- An affine map fixing the place at infinity cannot permute a
nonprogression real triple nontrivially. -/
theorem ordered_affine_three {a b c m d : ℚ} (ab : a < b) (bc : b < c)
    (notAP : a+c ≠ 2*b) (mn : m ≠ 0)
    (A : m*a+d=a ∨ m*a+d=b ∨ m*a+d=c)
    (B : m*b+d=a ∨ m*b+d=b ∨ m*b+d=c)
    (C : m*c+d=a ∨ m*c+d=b ∨ m*c+d=c) : m=1 ∧ d=0 := by
  by_cases mp : 0 < m
  · have u : m*a+d < m*b+d := by
      simpa only [add_comm] using add_lt_add_right (mul_lt_mul_of_pos_left ab mp) d
    have v : m*b+d < m*c+d := by
      simpa only [add_comm] using add_lt_add_right (mul_lt_mul_of_pos_left bc mp) d
    obtain hA | hA | hA := A <;> obtain hB | hB | hB := B <;> obtain hC | hC | hC := C <;>
      try (exfalso; linarith only [ab, bc, u, v, hA, hB, hC])
    have e : (m-1)*(b-a)=0 := by linear_combination hB-hA
    have mm := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_pos.mpr ab).ne')
    exact ⟨mm, by rw [mm, one_mul] at hA; linarith only [hA]⟩
  · have ml : m < 0 := lt_of_le_of_ne (le_of_not_gt mp) mn
    have u : m*b+d < m*a+d := by
      simpa only [add_comm] using add_lt_add_right (mul_lt_mul_of_neg_left ab ml) d
    have v : m*c+d < m*b+d := by
      simpa only [add_comm] using add_lt_add_right (mul_lt_mul_of_neg_left bc ml) d
    obtain hA | hA | hA := A <;> obtain hB | hB | hB := B <;> obtain hC | hC | hC := C <;>
      try (exfalso; linarith only [ab, bc, u, v, hA, hB, hC])
    have e : (m+1)*(c-a)=0 := by linear_combination hC-hA
    have mm : m= -1 := by linarith only [(mul_eq_zero.mp e).resolve_right (sub_pos.mpr (ab.trans bc)).ne']
    rw [mm] at hA hB
    exfalso
    exact notAP (by linarith only [hA, hB])

/-- Taking the sum of an affine permutation of an orbit detects its translation term. -/
theorem orbit_trace {G : Type*} [AddCommGroup G] {n : ℕ} (P : Fin n → G)
    (σ : Equiv.Perm (Fin n)) (f : G →+ G) (T : G)
    (perm : ∀ i, P (σ i) = f (P i)+T) :
    n • T = (∑ i, P i) - f (∑ i, P i) := by
  have e := Equiv.sum_comp σ P
  simp_rw [perm] at e
  rw [Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at e
  calc
    n • T = (f (∑ i, P i)+n • T) - f (∑ i, P i) := by abel
    _ = _ := by rw [e]

/-- A degree-three pole divisor with group sum zero forces the offset
of a lifted affine map to be killed by three. The geometric hypothesis
is equality of the group sums of the two pole divisors. -/
theorem pole_sum_torsion {G : Type*} [AddCommGroup G] (P : Fin 3 → G) (f : G →+ G) (T : G)
    (total : ∑ i, P i = 0) (same : ∑ i, (f (P i)+T) = ∑ i, P i) : (3:ℕ) • T = 0 := by
  simpa only [Finset.sum_add_distrib, ← map_sum, total, map_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] using same

/-- A rational orbit of size one or two cannot be preserved by a
reflection from the rational isogeny image if its trace lies outside
that image and its triple lies inside. -/
theorem reflection_trace_obstruction {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    {P T : G} (hT : T ∈ H) (h3 : (3:ℕ) • P ∈ H) {m : ℕ}
    (trace : m • T = (2:ℕ) • P) : P ∈ H := by
  have h2 : (2:ℕ) • P ∈ H := trace ▸ H.nsmul_mem hT m
  have h : (3:ℕ) • P - (2:ℕ) • P = P := by abel
  exact h ▸ H.sub_mem h3 h2

end OMA.SemiMagicCubes.WholeSquareBandAffineLifts

#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.flex_secant
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.rotation_twice_value
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.rotation_fixed
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.reflected_values
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.reflection_fixed
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.rotation_lift_factors
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.reflection_lift_factors
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.no_real_rotation_level
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.exceptional_reflections_leave_positive
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.physical_gap_noncube
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.physical_gap_not_twice_cube
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.physical_shift_regular
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.physical_fixed_level_excluded
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.physical_finite_branch_empty
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.ordered_affine_three
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.orbit_trace
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.pole_sum_torsion
#print axioms OMA.SemiMagicCubes.WholeSquareBandAffineLifts.reflection_trace_obstruction
